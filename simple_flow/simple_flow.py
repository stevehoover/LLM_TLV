#!/usr/bin/env python3
"""Simple Verilog -> TL-Verilog flow. See README.md.

  1. convert   one LLM call converts the whole module to TL-Verilog
  2. compile   SandPiper + Yosys elaboration and lint; errors (mapped back to
               TL-Verilog lines) go back to the same conversion conversation,
               up to --max-fix retries
  3. match     one LLM call writes EQY match lines (validated; lines naming
               a top-level port are dropped, EQY matches ports by name)
  4. eqy       EQY: original vs generated; verdict from exit code + status
               files. On failure: the debug agent (up to --debug-rounds
               rounds; it may edit converted.tlv only, the flow recompiles,
               rematches and reruns EQY), then a written router handoff.
  5. trust     on an EQY pass: mutation check (3 planted bugs must all FAIL)
               and EQY for each --config parameter set.

Usage:
  python3 simple_flow/simple_flow.py --verilog <file.v> --top <module> --out <run_dir>
      [--model sonnet] [--match-model <m>] [--max-fix 3] [--define NAME ...]
      [--system-prompt PATH] [--param NAME=VALUE ...] [--config NAME:P=V[,P=V] ...]
      [--debug-rounds 2] [--mutations 3|0] [--mutation-seed 1]
      [--tlv <converted.tlv>]   # skip step 1, compile a supplied TL-Verilog file
      [--gen-sv <generated.sv>] # skip steps 1-2, run 3-5 on a supplied gate
      [--match-file F] [--config-match NAME=F ...]   # supplied match lines, no mapping call
      [--gold-port-rename OLD=NEW ...]               # gold port renamed before EQY
      [--m5 NAME=ARGS ... --m5-default NAME]         # one SandPiper output per M5 config;
                                                     # --config NAME:P=V@M5NAME picks the gate

Calibration options (Dec 17), for judging the old step-by-step flow's files
with the old flow's own setup: --match-file / --config-match take match
lines (Verilog names) instead of the mapping call; they pass the same
validation and port/namesake filter as LLM lines. --gold-port-rename
applies the old flow's prepared.sv port rename to the original Verilog
inside Yosys (the rename fails if OLD is missing or NEW exists). --m5 gives
the old flow's config.json M5_configs; each is compiled from the same
TL-Verilog, and each --config names the one it is proven against.
"""

import argparse
import glob
import json
import os
import shutil
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from lib import (abc_check, debug_agent, eqy_check, handoff, llm, provenance, quality, report,  # noqa: E402
                 sandpiper, soundness, tb_step, trust)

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
        self.info = {}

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
            **self.info,
            "wall_s": round(time.time() - self.t0, 1),
            "llm_calls": len(calls),
            "models_used": sorted({m for c in calls for m in (c.get("models") or [])}),
            "llm_cost_usd": round(sum(c.get("total_cost_usd") or 0 for c in calls), 4),
            "llm_output_tokens": sum(c.get("output_tokens") or 0 for c in calls),
            "llm_input_tokens": sum((c.get("input_tokens") or 0)
                                    + (c.get("cache_creation_input_tokens") or 0)
                                    + (c.get("cache_read_input_tokens") or 0) for c in calls),
        }
        with open(os.path.join(self.out, "summary.json"), "w") as f:
            json.dump(summary, f, indent=2)
        if final:
            report.write(self.out, summary, self.info.get("top", ""))
        return summary


def compile_one(run, tlv, gen, top, original, label, m5_name=None):
    t0 = time.time()
    m5_args = run.m5.get(m5_name or run.m5_default, [])
    ok, log = sandpiper.compile_tlv(tlv, gen, top, os.path.join(run.out, "compile"),
                                    reference_sv=original, m5_args=m5_args)
    if ok:
        dc = soundness.directive_check(read(tlv), read(gen))
        if not dc["pass"]:
            ok = False
            log += ("\nlint: preprocessor directives are not allowed (the proof reads the design "
                    "with FORMAL defined, so a directive can hide logic from it): "
                    + "; ".join(dc["directives"]) + "\n")
    with open(os.path.splitext(gen)[0] + ".compile.log", "w") as f:
        f.write(log)
    run.step("compile", "pass" if ok else "fail", attempt=label, m5=m5_name or run.m5_default,
             wall_s=round(time.time() - t0, 1))
    return ok, log


def compile_m5_gates(args, run, original):
    """One gate per non-default --m5 configuration, from converted.tlv.
    Returns {m5 name: gate path} (default -> generated.sv) or None on a
    compile failure."""
    gates = {run.m5_default: os.path.join(run.out, "generated.sv")} if run.m5 else {}
    for name in sorted(run.m5):
        if name == run.m5_default:
            continue
        gen = os.path.join(run.out, f"generated_{name}.sv")
        ok, _ = compile_one(run, os.path.join(run.out, "converted.tlv"), gen, args.top, original,
                            f"m5_{name}", m5_name=name)
        if not ok:
            return None
        gates[name] = gen
    return gates


def supplied_match(path, run, generated, args, params=()):
    """Match lines from a file, through the same checks as the mapping
    call's lines. Returns (accepted, rejected, dropped)."""
    accepted, rejected = eqy_check.filter_match_lines(read(path))
    run.last_match_raw = list(accepted)
    gold = eqy_check.design_names(os.path.join(run.out, "original.sv"), args.top, args.define,
                                  params, args.eqy_recipe, args.renames)
    gate = eqy_check.design_names(generated, args.top, args.define, params, args.eqy_recipe)
    accepted, dropped = eqy_check.drop_port_lines(accepted, gold[0], gate[0], gold[1], gate[1])
    return accepted, rejected, dropped


def convert_and_compile(args, run, original, system):
    """Steps 1 and 2. Returns (path to generated .sv or None, reason)."""
    session = None
    if args.tlv:
        tlv = os.path.join(run.out, "attempt_0.tlv")
        shutil.copy(args.tlv, tlv)
        run.step("convert", "skipped", detail=f"TL-Verilog supplied: {args.tlv}")
        gen = os.path.join(run.out, "attempt_0.sv")
        try:
            ok, _ = compile_one(run, tlv, gen, args.top, original, 0)
        except sandpiper.TermsNotAccepted as e:
            run.step("compile", "blocked_tos", detail=str(e))
            return None, "blocked_tos"
        if not ok:
            if args.debug_rounds > 0:
                run.supplied_compile_log = read(os.path.splitext(gen)[0] + ".compile.log")
                shutil.copy(tlv, os.path.join(run.out, "converted.tlv"))
                return None, "supplied_tlv_does_not_compile_to_debug"
            return None, "supplied_tlv_does_not_compile"
        shutil.copy(tlv, os.path.join(run.out, "converted.tlv"))
        shutil.copy(gen, os.path.join(run.out, "generated.sv"))
        return os.path.join(run.out, "generated.sv"), "ok"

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
        with open(os.path.join(run.out, f"reply_{attempt}.txt"), "w") as f:
            f.write(reply)
        tlv = os.path.join(run.out, f"attempt_{attempt}.tlv")
        with open(tlv, "w") as f:
            f.write(llm.extract_tlv(reply))
        run.step(label, "tlv_written", file=os.path.basename(tlv),
                 cost_usd=rec.get("total_cost_usd"), out_tokens=rec.get("output_tokens"),
                 wall_s=rec.get("wall_s"))

        gen = os.path.join(run.out, f"attempt_{attempt}.sv")
        try:
            ok, log = compile_one(run, tlv, gen, args.top, original, attempt)
        except sandpiper.TermsNotAccepted as e:
            run.step("compile", "blocked_tos", detail=str(e))
            return None, "blocked_tos"
        if ok:
            shutil.copy(tlv, os.path.join(run.out, "converted.tlv"))
            shutil.copy(gen, os.path.join(run.out, "generated.sv"))
            return os.path.join(run.out, "generated.sv"), "ok"
        located = sandpiper.locate_errors(log, gen, tlv) or "(no Yosys error on a generated line; see the log)"
        with open(os.path.join(run.out, f"attempt_{attempt}.located.txt"), "w") as f:
            f.write(located + "\n")
        text = prompt("fix.md", ATTEMPT=str(attempt + 1), MAX_ATTEMPTS=str(args.max_fix),
                      LOCATED=located, LOG=log[-12000:])
    return None, "compile_retries_exhausted"


def match_step(args, run, original, generated, system, gold_names, tag=""):
    if args.match_file:
        accepted, rejected, dropped = supplied_match(args.match_file, run, generated, args, args.params)
        with open(os.path.join(run.out, f"match_lines{tag}.eqy"), "w") as f:
            f.write("\n".join(accepted) + "\n")
        if rejected or dropped:
            with open(os.path.join(run.out, f"match_dropped{tag}.txt"), "w") as f:
                f.write("".join(f"{l}    # rejected: not a match line\n" for l in rejected))
                f.write("".join(f"{l}    # {why}\n" for l, why in dropped))
        run.step("match" + tag, "supplied", file=os.path.abspath(args.match_file),
                 accepted=len(accepted), rejected=len(rejected), dropped_lines=[l for l, _ in dropped])
        return accepted
    text = prompt("match.md", TOP=args.top, GOLD=read(original), GATE=read(generated))
    try:
        reply, rec = llm.call(text, system=system, model=args.match_model or args.model,
                              run_dir=run.out, label="match" + tag,
                              max_budget_usd=args.max_budget_usd)
    except llm.LLMError as e:
        run.step("match" + tag, "llm_error", detail=str(e))
        return None
    with open(os.path.join(run.out, f"match_reply{tag}.txt"), "w") as f:
        f.write(reply)
    accepted, rejected = eqy_check.filter_match_lines(llm.extract_block(reply))
    run.last_match_raw = list(accepted)
    gate_ports, gate_nets = eqy_check.design_names(generated, args.top, args.define, args.params,
                                                   args.eqy_recipe)
    accepted, dropped = eqy_check.drop_port_lines(accepted, gold_names[0], gate_ports,
                                                  gold_names[1], gate_nets)
    with open(os.path.join(run.out, f"match_lines{tag}.eqy"), "w") as f:
        f.write("\n".join(accepted) + "\n")
    if rejected:
        with open(os.path.join(run.out, f"match_rejected{tag}.txt"), "w") as f:
            f.write("\n".join(rejected) + "\n")
    if dropped:
        with open(os.path.join(run.out, f"match_dropped{tag}.txt"), "w") as f:
            f.write("".join(f"{l}    # {why}\n" for l, why in dropped))
    run.step("match" + tag, "ok", accepted=len(accepted), rejected=len(rejected),
             dropped_lines=[l for l, _ in dropped],
             cost_usd=rec.get("total_cost_usd"), out_tokens=rec.get("output_tokens"),
             wall_s=rec.get("wall_s"))
    return accepted


def run_eqy_step(args, run, original, generated, accepted, tag=""):
    eqy_file = os.path.join(run.out, f"check{tag}.eqy")
    eqy_check.write_eqy(eqy_file, original, generated, args.top, accepted,
                        solver=eqy_check.default_solver(), defines=args.define, params=args.params,
                        recipe=args.eqy_recipe, renames=args.renames)
    workdir = os.path.join(run.out, f"eqy_out{tag}")
    verdict = eqy_check.run_eqy(eqy_file, workdir, accepted, timeout=args.eqy_timeout)
    verdict["workdir"] = workdir
    if verdict["timed_out"] and args.abc_on_timeout:
        # EQY gave no answer. ABC dprove on the whole-module miter decides, and
        # a pass is labelled "proved by ABC only" everywhere (see lib/abc_check.py).
        abc = abc_check.run_abc(original, generated, args.top, os.path.join(run.out, f"abc_out{tag}"),
                                defines=args.define, params=args.params, renames=args.renames,
                                timeout=args.abc_timeout)
        verdict["abc"] = abc
        if abc["pass"]:
            verdict["pass"] = True
            verdict["proved_by"] = "abc_only"
        else:
            verdict["reasons"].append(f"ABC dprove after the EQY timeout: {abc['verdict']}"
                                      + (f" ({abc['error']})" if abc.get("error") else ""))
    run.info["proved_by"] = verdict.get("proved_by", "eqy" if verdict["pass"] else None)
    outcome = "fail" if not verdict["pass"] else ("pass_abc_only" if verdict.get("proved_by") else "pass")
    run.step("eqy" + tag, outcome, **verdict)
    run.info["eqy_partitions"] = verdict["partitions"]
    return eqy_file, verdict


def trust_step(args, run, original, generated, accepted, clock_only=False):
    """Returns (ok, why): ok if every trust gate that counts toward PASS held
    (3/3 mutants caught, every --config proven). clock_only: EQY timed out
    and ABC proved the pair, so the checks that need EQY are skipped and
    listed in summary.json "trust_skipped"."""
    ok, why = True, []
    cc = soundness.clock_check(original, generated, args.top, args.define, args.params,
                               renames=args.renames)
    run.info["clock_check"] = cc
    run.step("clock_check", "pass" if cc["pass"] else "fail",
             detail="" if cc["pass"] else f"gate-only clocks {cc.get('gate_only')} {cc.get('error', '')[:300]}")
    if not cc["pass"]:
        ok = False
        why.append("clock check: gate clocks flops from a net gold does not")
    if clock_only:
        run.info["trust_skipped"] = [x for x, on in (("mutation check (needs EQY, which timed out)", args.mutations),
                                                     ("parameter configurations (need EQY)", args.config)) if on]
        return ok, why
    if args.mutations:
        m = trust.mutation_check(run.out, original, generated, args.top, accepted,
                                 defines=args.define, params=args.params, seed=args.mutation_seed,
                                 recipe=args.eqy_recipe, renames=args.renames)
        run.info["mutation"] = {"caught": m["caught"], "total": m["total"]}
        run.step("mutation", f"{m['caught']}/{m['total']} caught",
                 mutants=[{k: r.get(k) for k in ("kind", "line", "before", "after", "caught",
                                                  "partitions", "partition_status_counts", "error",
                                                  "fallback")}
                          for r in m["mutants"]])
        if not m["caught"] == m["total"] == 3:
            ok = False
            why.append(f"mutation {m['caught']}/{m['total']}")
    if args.config:
        parsed = [trust.parse_config_m5(c) for c in args.config]
        configs = [(n, p) for n, p, _ in parsed]
        gates = {}
        for n, p, m5 in parsed:
            if m5 is not None:
                if m5 not in (run.m5_gates or {}):
                    raise SystemExit(f"--config {n}: M5 configuration {m5} not given with --m5")
                gates[n] = run.m5_gates[m5]
        cmatch = {}
        for n, p, m5 in parsed:
            if n in args.config_match_files:
                acc, rej = eqy_check.filter_match_lines(read(args.config_match_files[n]))
                cmatch[n] = acc
                run.step(f"match_config_{n}", "supplied", file=args.config_match_files[n],
                         valid=len(acc), rejected=len(rej))
        # Validated lines, filtered per configuration inside config_check.
        res = trust.config_check(run.out, original, generated, args.top, run.last_match_raw, configs,
                                 defines=args.define, recipe=args.eqy_recipe, gates=gates,
                                 config_match=cmatch, renames=args.renames, refilter=True)
        run.info["configs"] = {n: r["pass"] for n, r in res.items()}
        run.step("configs", f"{sum(r['pass'] for r in res.values())}/{len(res)} pass",
                 results={n: {k: r.get(k) for k in ("pass", "partitions", "reasons", "match_lines",
                                                     "dropped_lines")}
                          for n, r in res.items()})
        bad = [n for n, r in res.items() if not r["pass"]]
        if bad:
            ok = False
            why.append(f"configs failed: {bad}")
    return ok, why


def tb_run(args, run, generated):
    """Step 6, after the proof: the project's own testbench with the converted
    module in place of the original (lib/tb_step.py). Returns the short
    record stored in summary.json "tb", or None when no --tb-command was given."""
    if not args.tb_command:
        return None
    rep = tb_step.Step(args.tb_project, args.tb_module_file, args.top, generated, args.tb_command,
                       os.path.join(run.out, "tb"), pass_regex=args.tb_pass_regex, model=args.model,
                       max_rounds=args.tb_rounds, timeout=args.tb_timeout).run(read(os.path.join(HERE, "prompts", "tb_update.md")))
    tb = {k: rep.get(k) for k in ("status", "baseline", "swapped_before_edit", "final", "rounds_used",
                                  "changed_files", "testbench_sees_module", "wall_s")}
    run.info["tb"] = tb
    run.step("testbench", rep["status"], **tb)
    return tb


def debug_loop(args, run, original, generated, eqy_file, verdict, accepted, conv_system,
               compile_log=""):
    """Up to --debug-rounds agent rounds. Returns (generated, accepted, verdict, rounds_used)."""
    sys_text = read(os.path.join(HERE, "prompts", "debug_system.md"))
    if conv_system != read(os.path.join(HERE, "prompts", "system.md")):
        sys_text += "\n\n# TL-Verilog conversion rules (same as the conversion call)\n\n" + conv_system
    req = debug_agent.DebugRequest(
        top=args.top, original_sv=original, generated_sv=generated,
        converted_tlv=os.path.join(run.out, "converted.tlv"), eqy_file=eqy_file,
        eqy_workdir=verdict["workdir"], verdict=verdict,
        match_lines=accepted, compile_log=compile_log[-12000:])
    for r in range(1, args.debug_rounds + 1):
        compile_note = ("- `compile.log`: your previous edit did not compile; this is the log.\n"
                        if req.compile_log else "")
        text = prompt("debug.md", TOP=args.top, ROUND=str(r), MAX_ROUNDS=str(args.debug_rounds),
                      COMPILE_NOTE=compile_note,
                      REASONS="\n".join(f"- {x}" for x in verdict["reasons"]) or "- (compile failure)")
        res = debug_agent.run(req, run.out, prompt_text=text, system=sys_text, model=args.model,
                              round_no=r, max_budget_usd=args.max_budget_usd)
        run.step(f"debug_{r}", res.action, detail=res.notes[:600], changed_files=res.changed_files)
        if res.action != "tlv":
            continue
        gen = os.path.join(run.out, f"debug_{r}.sv")
        ok, log = compile_one(run, res.tlv_path, gen, args.top, original, f"debug_{r}")
        req.converted_tlv = res.tlv_path
        if not ok:
            req.compile_log = log[-12000:]
            continue
        req.compile_log = ""
        tag = f"_debug_{r}"
        acc = match_step(args, run, original, gen, run.system_default, run.gold_names, tag)
        if acc is None:
            continue
        eqy_file, verdict = run_eqy_step(args, run, original, gen, acc, tag)
        if verdict["pass"]:
            shutil.copy(res.tlv_path, os.path.join(run.out, "converted.tlv"))
            shutil.copy(gen, os.path.join(run.out, "generated.sv"))
            return gen, acc, verdict, r
        req.generated_sv, req.eqy_file, req.verdict, req.match_lines = gen, eqy_file, verdict, acc
        req.eqy_workdir = verdict["workdir"]
    return generated, accepted, verdict, args.debug_rounds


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
    ap.add_argument("--param", action="append", default=[], metavar="NAME=VALUE",
                    help="module parameter for the main EQY run, both sides (chparam -set)")
    ap.add_argument("--config", action="append", default=[], metavar="NAME:P=V[,P=V]",
                    help="extra parameter configuration proven after a pass (trust check b)")
    ap.add_argument("--system-prompt", default=None,
                    help="system prompt file for the conversion and fix calls (default prompts/system.md)")
    ap.add_argument("--debug-rounds", type=int, default=2, help="debug agent rounds on EQY failure (0 = off)")
    ap.add_argument("--mutations", type=int, default=3, choices=(0, 3),
                    help="mutation check on a pass: 3 planted bugs (0 = off)")
    ap.add_argument("--mutation-seed", type=int, default=1)
    ap.add_argument("--eqy-recipe", choices=sorted(eqy_check.RECIPES), default=eqy_check.DEFAULT_RECIPE,
                    help="EQY [script] recipe: main = origin/main fev.eqy (default); strict = main read "
                         "without -formal, plus memory -nordff and clk2fflogic; prep = v1")
    ap.add_argument("--eqy-timeout", type=int, default=1800, help="seconds before an EQY run is stopped")
    ap.add_argument("--abc-on-timeout", action="store_true",
                    help="when EQY times out, let ABC dprove decide; a pass is reported as pass_abc_only")
    ap.add_argument("--abc-timeout", type=int, default=600, help="seconds for the ABC run")
    ap.add_argument("--tb-command", default="",
                    help="shell command that runs the project's own testbench from the project root "
                         "(exit code 0 = it ran). Given: after an EQY pass the converted module replaces "
                         "the original in a copy of the project and the testbench is run again")
    ap.add_argument("--tb-project", help="project directory (copied, never written)")
    ap.add_argument("--tb-module-file", help="the original module's file, relative to --tb-project")
    ap.add_argument("--tb-pass-regex", help="text the testbench output must contain for a pass")
    ap.add_argument("--tb-rounds", type=int, default=2, help="agent rounds to update testbench and build files")
    ap.add_argument("--tb-timeout", type=int, default=120, help="seconds per simulation")
    ap.add_argument("--tlv", help="supplied TL-Verilog: skip step 1")
    ap.add_argument("--gen-sv", help="supplied SandPiper-generated Verilog: skip steps 1-2")
    ap.add_argument("--serv-dir", default="<path/to/serv>", help="for the router handoff text")
    ap.add_argument("--match-file", help="supplied match lines (Verilog names): no mapping call")
    ap.add_argument("--config-match", action="append", default=[], metavar="NAME=FILE",
                    help="supplied match lines for one --config")
    ap.add_argument("--gold-port-rename", action="append", default=[], metavar="OLD=NEW",
                    help="rename a gold (original) port before EQY, e.g. i_clk=clk")
    ap.add_argument("--m5", action="append", default=[], metavar="NAME=ARGS",
                    help="M5 configuration: SandPiper args '--m5def N=V ...'")
    ap.add_argument("--m5-default", help="M5 configuration of the main EQY run (required with --m5)")
    args = ap.parse_args()
    args.params = trust.parse_params(",".join(args.param))
    args.renames = eqy_check.parse_renames(args.gold_port_rename)
    args.config_match_files = dict(x.split("=", 1) for x in args.config_match)
    if args.tb_command and not (args.tb_project and args.tb_module_file):
        ap.error("--tb-command needs --tb-project and --tb-module-file")

    tool_path()
    os.makedirs(args.out, exist_ok=True)
    run = Run(os.path.abspath(args.out))
    run.m5 = {}
    for spec in args.m5:
        name, _, m5text = spec.partition("=")
        if not eqy_check.IDENT.fullmatch(name):
            ap.error(f"bad --m5 name in {spec!r}")
        run.m5[name] = sandpiper.parse_m5_args(m5text)
    if run.m5 and args.m5_default not in run.m5:
        ap.error("--m5 needs --m5-default naming one of the --m5 configurations")
    run.m5_default = args.m5_default
    run.m5_gates = None
    run.info["calibration"] = {"match_file": args.match_file, "config_match": args.config_match_files,
                               "gold_port_renames": args.renames, "m5": args.m5,
                               "m5_default": args.m5_default}
    original = os.path.join(run.out, "original.sv")
    shutil.copy(args.verilog, original)
    run.system_default = read(os.path.join(HERE, "prompts", "system.md"))
    conv_system = read(args.system_prompt) if args.system_prompt else run.system_default
    run.info["eqy_recipe"] = args.eqy_recipe
    run.info["top"] = args.top
    run.info["defines"] = list(args.define)
    run.info["system_prompt"] = os.path.abspath(args.system_prompt) if args.system_prompt else "default"
    run.info["provenance"] = provenance.collect(llm.CLAUDE_CMD, args.system_prompt)

    for exe in ("yosys", "eqy"):
        if not shutil.which(exe):
            run.step("preflight", "fail", detail=f"{exe} not on PATH")
            run.save(final="preflight_fail")
            return 2
    if not llm.available():
        run.step("preflight", "fail", detail="claude CLI not on PATH")
        run.save(final="preflight_fail")
        return 2
    try:
        run.gold_names = eqy_check.design_names(original, args.top, args.define, args.params,
                                                args.eqy_recipe, args.renames)
    except RuntimeError as e:
        run.step("preflight", "fail", detail=f"--top {args.top} not readable in {args.verilog}: {e}")
        run.save(final="preflight_fail")
        return 2

    verdict, rounds = None, 0
    if args.gen_sv:
        generated = os.path.join(run.out, "generated.sv")
        shutil.copy(args.gen_sv, generated)
        run.step("convert", "skipped", detail=f"gate supplied: {args.gen_sv}")
        run.step("compile", "skipped")
    else:
        generated, why = convert_and_compile(args, run, original, conv_system)
        if why == "supplied_tlv_does_not_compile_to_debug":
            verdict = {"pass": False, "reasons": ["the TL-Verilog does not compile; see compile.log"],
                       "failing_partitions": [], "workdir": ""}
            generated, accepted, verdict, rounds = debug_loop(
                args, run, original, os.path.join(run.out, "attempt_0.sv"),
                os.path.join(run.out, "check.eqy"), verdict, [], conv_system,
                compile_log=run.supplied_compile_log)
            if not verdict["pass"]:
                handoff.write(run.out, args.top, args.verilog, "; ".join(verdict["reasons"]), args.serv_dir)
                run.info["debug_rounds_used"] = rounds
                run.save(final="compile_fail_after_debug")
                return 1
            why = "ok"
        if generated is None:
            if why == "blocked_tos":
                print("\nSTOPPED: accept the SandPiper Terms of Service yourself, then rerun:\n  "
                      + sandpiper.tos_accept_command())
            else:
                handoff.write(run.out, args.top, args.verilog, why, args.serv_dir)
            run.save(final=why)
            return 1

    if run.m5 and not args.gen_sv:
        run.m5_gates = compile_m5_gates(args, run, original)
        if run.m5_gates is None:
            run.save(final="m5_config_does_not_compile")
            return 1
    if verdict is None:
        accepted = match_step(args, run, original, generated, run.system_default, run.gold_names)
        if accepted is None:
            run.save(final="match_llm_error")
            return 1
        eqy_file, verdict = run_eqy_step(args, run, original, generated, accepted)
    if not verdict["pass"] and args.debug_rounds > 0 and not args.gen_sv and not rounds:
        generated, accepted, verdict, rounds = debug_loop(args, run, original, generated, eqy_file,
                                                          verdict, accepted, conv_system)
    run.info["debug_rounds_used"] = rounds
    tlv_final = os.path.join(run.out, "converted.tlv")
    if os.path.exists(tlv_final):
        run.info["quality"] = quality.measure(read(tlv_final), read(original))
    clog = sorted(glob.glob(os.path.join(run.out, "*.compile.log")))
    if clog:
        run.info["provenance"]["sandpiper_saas"] = provenance.sandpiper_versions(read(clog[0]))
    if verdict["pass"]:
        abc_only = verdict.get("proved_by") == "abc_only"
        trusted, why = trust_step(args, run, original, generated, accepted, clock_only=abc_only)
        tb = tb_run(args, run, generated)
        if tb and tb["status"] == "tb_fail":
            trusted = False
            why.append("the project's testbench fails with the converted module (tb/tb_report.json)")
        passthrough = run.info.get("quality", {}).get("passthrough", False)
        if passthrough:
            why.append("PASS-THROUGH: " + "; ".join(run.info["quality"]["hard_fails"]))
        run.info["not_pass_because"] = why
        suffix = "_after_debug" if rounds else ""
        if trusted and not passthrough:
            final = ("pass_abc_only" if abc_only else "pass") + suffix
        elif passthrough:
            final = "eqy_pass_passthrough" + suffix
        else:
            final = "eqy_pass_trust_failed" + suffix
        run.save(final=final)
        return 0 if final.startswith("pass") else 1

    path = handoff.write(run.out, args.top, args.verilog, "; ".join(verdict["reasons"]), args.serv_dir)
    run.step("router_handoff", "written", detail=path)
    run.save(final="eqy_fail_handed_off")
    return 1


if __name__ == "__main__":
    sys.exit(main())
