#!/usr/bin/env python3
"""Simple Verilog -> TL-Verilog flow (v1). See README.md.

  1. convert   one LLM call converts the whole module to TL-Verilog
  2. compile   SandPiper (+ Yosys elaboration); errors go back to the same
               conversion conversation, up to --max-fix retries
  3. match     one LLM call reads the original and the SandPiper-generated
               Verilog and writes EQY match lines (validated, nothing else)
  4. eqy       EQY: original vs generated; verdict from exit code + status
               files. On failure: debug agent (v1 stub), then a written
               handoff to the step-by-step router.

Usage:
  python3 simple_flow/simple_flow.py --verilog <file.v> --top <module> --out <run_dir>
      [--model sonnet] [--match-model <m>] [--max-fix 3] [--define NAME ...]
      [--gen-sv <generated.sv>]   # skip steps 1-2, run 3-4 on a supplied gate
"""

import argparse
import json
import os
import shutil
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from lib import debug_agent, eqy_check, handoff, llm, sandpiper  # noqa: E402

TOOLS = os.environ.get("SIMPLE_FLOW_TOOLS", os.path.join(HERE, ".tools"))


def tool_path():
    """Put the flow-local EQY/SBY build and the venv (z3, click) first on PATH."""
    extra = [os.path.join(TOOLS, "eqy", "bin"), os.path.join(TOOLS, "venv", "bin")]
    os.environ["PATH"] = os.pathsep.join([p for p in extra if os.path.isdir(p)]
                                         + [os.environ.get("PATH", "")])


def prompt(name, **subs):
    with open(os.path.join(HERE, "prompts", name)) as f:
        text = f.read()
    for k, v in subs.items():
        text = text.replace("{" + k + "}", v)
    return text


def read(path):
    with open(path) as f:
        return f.read()


class Run:
    def __init__(self, out):
        self.out = out
        self.steps = []
        self.t0 = time.time()

    def step(self, name, outcome, **info):
        rec = {"step": name, "outcome": outcome, **info}
        self.steps.append(rec)
        print(f"[{name}] {outcome}" + (f"  {info.get('detail', '')}" if info.get("detail") else ""))
        self.save()

    def save(self, final=None):
        calls = []
        cp = os.path.join(self.out, "calls.jsonl")
        if os.path.exists(cp):
            calls = [json.loads(l) for l in open(cp) if l.strip()]
        summary = {
            "steps": self.steps,
            "final": final,
            "wall_s": round(time.time() - self.t0, 1),
            "llm_calls": len(calls),
            "llm_cost_usd": round(sum(c.get("total_cost_usd") or 0 for c in calls), 4),
            "llm_output_tokens": sum(c.get("output_tokens") or 0 for c in calls),
            "llm_input_tokens": sum((c.get("input_tokens") or 0)
                                    + (c.get("cache_creation_input_tokens") or 0)
                                    + (c.get("cache_read_input_tokens") or 0) for c in calls),
        }
        with open(os.path.join(self.out, "summary.json"), "w") as f:
            json.dump(summary, f, indent=2)
        return summary


def convert_and_compile(args, run, original, system):
    """Steps 1 and 2. Returns path to generated .sv, or None (run.final set)."""
    session = None
    text = prompt("convert.md", TOP=args.top, VERILOG=read(original),
                  TLV_REFERENCE=read(os.path.join(HERE, "prompts", "tlv_reference.md")))
    for attempt in range(0, args.max_fix + 1):
        label = "convert" if attempt == 0 else f"fix_{attempt}"
        try:
            reply, rec = llm.call(text, system=system, model=args.model, run_dir=run.out,
                                  label=label, resume=session, persist=True,
                                  max_budget_usd=args.max_budget_usd)
        except llm.LLMError as e:
            run.step(label, "llm_error", detail=str(e))
            return None, "llm_error"
        session = session or rec.get("session_id")
        tlv = os.path.join(run.out, f"attempt_{attempt}.tlv")
        with open(tlv, "w") as f:
            f.write(llm.extract_block(reply, must_start="\\m5_TLV_version"))
        run.step(label, "tlv_written", file=os.path.basename(tlv),
                 cost_usd=rec.get("total_cost_usd"), out_tokens=rec.get("output_tokens"),
                 wall_s=rec.get("wall_s"))

        gen = os.path.join(run.out, f"attempt_{attempt}.sv")
        t0 = time.time()
        try:
            ok, log = sandpiper.compile_tlv(tlv, gen, args.top, os.path.join(run.out, "compile"))
        except sandpiper.TermsNotAccepted as e:
            run.step("compile", "blocked_tos", detail=str(e))
            return None, "blocked_tos"
        with open(os.path.join(run.out, f"attempt_{attempt}.compile.log"), "w") as f:
            f.write(log)
        if ok:
            run.step("compile", "pass", attempt=attempt, wall_s=round(time.time() - t0, 1))
            shutil.copy(tlv, os.path.join(run.out, "converted.tlv"))
            shutil.copy(gen, os.path.join(run.out, "generated.sv"))
            return os.path.join(run.out, "generated.sv"), "ok"
        run.step("compile", "fail", attempt=attempt, wall_s=round(time.time() - t0, 1))
        text = prompt("fix.md", ATTEMPT=str(attempt + 1), MAX_ATTEMPTS=str(args.max_fix),
                      LOG=log[-12000:])
    return None, "compile_retries_exhausted"


def match_step(args, run, original, generated, system):
    text = prompt("match.md", TOP=args.top, GOLD=read(original), GATE=read(generated))
    try:
        reply, rec = llm.call(text, system=system, model=args.match_model or args.model,
                              run_dir=run.out, label="match",
                              max_budget_usd=args.max_budget_usd)
    except llm.LLMError as e:
        run.step("match", "llm_error", detail=str(e))
        return None
    with open(os.path.join(run.out, "match_reply.txt"), "w") as f:
        f.write(reply)
    accepted, rejected = eqy_check.filter_match_lines(llm.extract_block(reply))
    with open(os.path.join(run.out, "match_lines.eqy"), "w") as f:
        f.write("\n".join(accepted) + "\n")
    if rejected:
        with open(os.path.join(run.out, "match_rejected.txt"), "w") as f:
            f.write("\n".join(rejected) + "\n")
    run.step("match", "ok", accepted=len(accepted), rejected=len(rejected),
             cost_usd=rec.get("total_cost_usd"), out_tokens=rec.get("output_tokens"),
             wall_s=rec.get("wall_s"))
    return accepted


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--verilog", required=True, help="original Verilog file (gold)")
    ap.add_argument("--top", required=True, help="top module name")
    ap.add_argument("--out", required=True, help="run directory (created)")
    ap.add_argument("--model", default=os.environ.get("SIMPLE_FLOW_MODEL", "sonnet"))
    ap.add_argument("--match-model", default=None, help="model for step 3 (default: --model)")
    ap.add_argument("--max-fix", type=int, default=3, help="compile-fix retries after the first conversion")
    ap.add_argument("--max-budget-usd", type=float, default=3.0, help="per-call cap passed to claude -p")
    ap.add_argument("--define", action="append", default=[], help="Verilog define for both EQY sides")
    ap.add_argument("--gen-sv", help="supplied SandPiper-generated Verilog: skip steps 1-2")
    ap.add_argument("--serv-dir", default="<path/to/serv>", help="for the router handoff text")
    args = ap.parse_args()

    tool_path()
    os.makedirs(args.out, exist_ok=True)
    run = Run(os.path.abspath(args.out))
    original = os.path.join(run.out, "original.sv")
    shutil.copy(args.verilog, original)
    system = read(os.path.join(HERE, "prompts", "system.md"))

    for exe in ("yosys", "eqy"):
        if not shutil.which(exe):
            run.step("preflight", "fail", detail=f"{exe} not on PATH")
            run.save(final="preflight_fail")
            return 2
    if not llm.available():
        run.step("preflight", "fail", detail="claude CLI not on PATH")
        run.save(final="preflight_fail")
        return 2

    if args.gen_sv:
        generated = os.path.join(run.out, "generated.sv")
        shutil.copy(args.gen_sv, generated)
        run.step("convert", "skipped", detail=f"gate supplied: {args.gen_sv}")
        run.step("compile", "skipped")
    else:
        generated, why = convert_and_compile(args, run, original, system)
        if generated is None:
            if why == "blocked_tos":
                print("\nSTOPPED: accept the SandPiper Terms of Service yourself, then rerun:\n  "
                      + sandpiper.tos_accept_command())
            else:
                handoff.write(run.out, args.top, args.verilog, why, args.serv_dir)
            run.save(final=why)
            return 1

    accepted = match_step(args, run, original, generated, system)
    if accepted is None:
        run.save(final="match_llm_error")
        return 1

    eqy_file = os.path.join(run.out, "check.eqy")
    eqy_check.write_eqy(eqy_file, original, generated, args.top, accepted,
                        solver=eqy_check.default_solver(), defines=args.define)
    verdict = eqy_check.run_eqy(eqy_file, os.path.join(run.out, "eqy_out"), accepted)
    run.step("eqy", "pass" if verdict["pass"] else "fail", **verdict)
    if verdict["pass"]:
        run.save(final="pass")
        return 0

    dres = debug_agent.run(debug_agent.DebugRequest(
        top=args.top, original_sv=original, generated_sv=generated,
        converted_tlv=os.path.join(run.out, "converted.tlv"), eqy_file=eqy_file,
        eqy_workdir=os.path.join(run.out, "eqy_out"), verdict=verdict,
        match_lines=accepted), run.out)
    run.step("debug_agent", dres.action, detail=dres.notes)
    path = handoff.write(run.out, args.top, args.verilog, "; ".join(verdict["reasons"]), args.serv_dir)
    run.step("router_handoff", "written", detail=path)
    run.save(final="eqy_fail_handed_off")
    return 1


if __name__ == "__main__":
    sys.exit(main())
