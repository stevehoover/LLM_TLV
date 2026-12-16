"""Step 4 failure path: Verilog-level debug agent.

On an EQY failure the flow calls `claude -p` WITH tools in a sandbox
directory inside the run directory, debug_round_<N>/, with permission mode
dontAsk and only these allow rules: Read(./**), Glob(./**), Grep(./**) and
Edit(./converted.tlv). Reads outside the sandbox (for example the old
proven TL-Verilog next to the original Verilog) are denied. The sandbox holds copies of the original
Verilog, the TL-Verilog, the generated Verilog, the .eqy file, the match
lines, and the logs of the failing EQY partitions.

The agent may change converted.tlv only. After it returns, the flow (1)
hashes every file in the sandbox: if anything other than converted.tlv was
created, changed or deleted, the round is discarded; (2) reads the saved
session transcript (debug_transcript_<N>.jsonl in the run dir) and
discards the round if any tool call that succeeded named a path outside
the sandbox. Denied attempts are logged. The agent
never decides pass or fail; the flow recompiles, rematches and reruns EQY
itself (simple_flow.py). Rounds are capped by the caller (default 2).
"""

import glob
import hashlib
import json
import os
import shutil
from dataclasses import asdict, dataclass, field

from . import llm

EDITABLE = "converted.tlv"
TOOLS = "Read,Edit,Glob,Grep"
ALLOWED = ["Read(./**)", "Glob(./**)", "Grep(./**)", f"Edit(./{EDITABLE})"]
PATH_KEYS = ("file_path", "path", "notebook_path")


@dataclass
class DebugRequest:
    top: str
    original_sv: str          # gold: the Verilog we started from
    generated_sv: str         # gate: SandPiper output for converted_tlv
    converted_tlv: str        # the TL-Verilog under test
    eqy_file: str             # the .eqy that failed
    eqy_workdir: str          # EQY's output dir (status files, traces)
    verdict: dict             # from eqy_check.read_verdict
    match_lines: list = field(default_factory=list)
    compile_log: str = ""     # set when the previous round's TLV did not compile


@dataclass
class DebugResult:
    # "none": no usable change (agent made no edit, or the round was discarded).
    # "tlv": a new TL-Verilog file at tlv_path; the flow reruns steps 2 to 4.
    action: str = "none"
    tlv_path: str = ""
    notes: str = ""
    changed_files: list = field(default_factory=list)


def snapshot(d):
    """{relative path: sha256} of every file under d."""
    out = {}
    for root, _dirs, files in os.walk(d):
        for name in files:
            p = os.path.join(root, name)
            with open(p, "rb") as f:
                out[os.path.relpath(p, d)] = hashlib.sha256(f.read()).hexdigest()
    return out


def changed(before, after):
    keys = set(before) | set(after)
    return sorted(k for k in keys if before.get(k) != after.get(k))


def audit_transcript(transcript, sandbox):
    """Tool calls in a stream-json transcript that named a path outside the
    sandbox. Returns (outside_ok, outside_denied): calls whose result was
    not an error (the agent got data) and calls that were refused."""
    import json as _json
    sandbox = os.path.realpath(sandbox)
    uses, errors = {}, {}
    with open(transcript) as f:
        for line in f:
            try:
                ev = _json.loads(line)
            except ValueError:
                continue
            msg = ev.get("message") or {}
            for c in msg.get("content") or []:
                if not isinstance(c, dict):
                    continue
                if c.get("type") == "tool_use":
                    uses[c.get("id")] = (c.get("name"), c.get("input") or {})
                elif c.get("type") == "tool_result":
                    errors[c.get("tool_use_id")] = bool(c.get("is_error"))

    def outside(p):
        if not isinstance(p, str) or not p:
            return False
        full = os.path.realpath(p if os.path.isabs(p) else os.path.join(sandbox, p))
        return not (full == sandbox or full.startswith(sandbox + os.sep))

    ok, denied = [], []
    for uid, (name, inp) in uses.items():
        paths = [inp.get(k) for k in PATH_KEYS if inp.get(k)]
        pat = inp.get("pattern") if name == "Glob" else None
        if pat and (os.path.isabs(pat) or ".." in pat.split("/")):
            paths.append(pat)
        bad = [p for p in paths if outside(p)]
        if bad:
            (denied if errors.get(uid, True) else ok).append({"tool": name, "paths": bad})
    return ok, denied


def _copy_partition_logs(eqy_workdir, failing, dest, limit=12):
    """Copy the logs (not the solver models) of up to `limit` failing
    partitions: SBY logfile, engine logs, and any counterexample trace."""
    n = 0
    for part in failing[:limit]:
        for src in glob.glob(os.path.join(eqy_workdir, "strategies", part, "*")):
            strat = os.path.basename(src)
            for pat in ("status", "*/logfile.txt", "*/engine_*/logfile*.txt",
                        "*/engine_*/trace*.vcd", "*/engine_*/trace*.v"):
                for f in glob.glob(os.path.join(src, pat)):
                    if os.path.getsize(f) > 400_000:
                        continue
                    rel = os.path.relpath(f, src)
                    out = os.path.join(dest, part, strat, rel)
                    os.makedirs(os.path.dirname(out), exist_ok=True)
                    shutil.copy(f, out)
        n += 1
    return n


def build_sandbox(req, sandbox):
    if os.path.exists(sandbox):
        shutil.rmtree(sandbox)
    os.makedirs(sandbox)
    shutil.copy(req.original_sv, os.path.join(sandbox, "original.sv"))
    shutil.copy(req.converted_tlv, os.path.join(sandbox, EDITABLE))
    if os.path.exists(req.generated_sv):
        shutil.copy(req.generated_sv, os.path.join(sandbox, "generated.sv"))
    if os.path.exists(req.eqy_file):
        shutil.copy(req.eqy_file, os.path.join(sandbox, "check.eqy"))
    with open(os.path.join(sandbox, "match_lines.eqy"), "w") as f:
        f.write("\n".join(req.match_lines) + "\n")
    with open(os.path.join(sandbox, "verdict.json"), "w") as f:
        json.dump(req.verdict, f, indent=2)
    if req.compile_log:
        with open(os.path.join(sandbox, "compile.log"), "w") as f:
            f.write(req.compile_log)
    nparts = 0
    if req.eqy_workdir and os.path.isdir(req.eqy_workdir):
        nparts = _copy_partition_logs(req.eqy_workdir, req.verdict.get("failing_partitions", []),
                                      os.path.join(sandbox, "failing_partitions"))
        for name in ("partition.list", "matched.ids", "partition.log", "logfile.txt"):
            p = os.path.join(req.eqy_workdir, name)
            if os.path.exists(p):
                shutil.copy(p, os.path.join(sandbox, "eqy_" + name))
    return nparts


def run(req: DebugRequest, run_dir: str, *, prompt_text: str, system: str, model: str,
        round_no: int, max_budget_usd=None, timeout=1200) -> DebugResult:
    sandbox = os.path.join(run_dir, f"debug_round_{round_no}")
    build_sandbox(req, sandbox)
    with open(os.path.join(run_dir, f"debug_request_{round_no}.json"), "w") as f:
        json.dump(asdict(req), f, indent=2)

    before = snapshot(sandbox)
    transcript = os.path.join(run_dir, f"debug_transcript_{round_no}.jsonl")
    try:
        reply, rec = llm.call(prompt_text, system=system, model=model, run_dir=run_dir,
                              label=f"debug_{round_no}", tools=TOOLS, allowed_tools=ALLOWED,
                              cwd=sandbox, max_budget_usd=max_budget_usd, timeout=timeout,
                              transcript=transcript)
    except llm.LLMError as e:
        return DebugResult(action="none", notes=f"agent call failed: {e}")
    if not os.path.exists(transcript):
        return DebugResult(action="none", notes="discarded: no session transcript, reads cannot be verified")
    outside_ok, outside_denied = audit_transcript(transcript, sandbox)
    with open(os.path.join(run_dir, f"debug_audit_{round_no}.json"), "w") as f:
        json.dump({"outside_succeeded": outside_ok, "outside_denied": outside_denied}, f, indent=2)
    if outside_ok:
        return DebugResult(action="none",
                           notes=f"discarded: agent accessed paths outside the sandbox: {outside_ok}")
    with open(os.path.join(run_dir, f"debug_reply_{round_no}.txt"), "w") as f:
        f.write(reply)
    after = snapshot(sandbox)
    diff = changed(before, after)
    others = [p for p in diff if p != EDITABLE]
    if others:
        return DebugResult(action="none", changed_files=diff,
                           notes=f"discarded: agent changed files other than {EDITABLE}: {others}")
    if EDITABLE not in diff:
        return DebugResult(action="none", changed_files=diff,
                           notes="agent made no change to converted.tlv")
    out = os.path.join(run_dir, f"debug_{round_no}.tlv")
    shutil.copy(os.path.join(sandbox, EDITABLE), out)
    return DebugResult(action="tlv", tlv_path=out, changed_files=diff,
                       notes=reply.strip()[-1500:])
