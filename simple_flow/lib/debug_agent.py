"""Step 4 failure path, part 1: Verilog-level debug agent.

v1 is a STUB. The interface is wired so a real agent can drop in without
changing the driver: the driver builds a DebugRequest, calls run(), and acts
on the DebugResult.

Planned behavior (not implemented): an LLM call that reads the original
Verilog, the SandPiper-generated Verilog, the .eqy file and EQY's failing
partitions (strategies/<partition>/*/status plus the counterexample traces
EQY leaves there) and returns either revised match lines (re-run step 4 only)
or a revised TL-Verilog file (re-run steps 2 to 4), with a retry cap like
step 2.
"""

import json
import os
from dataclasses import asdict, dataclass, field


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


@dataclass
class DebugResult:
    # "none": no fix proposed, hand off to the router.
    # "match": new match lines in match_lines, re-run step 4.
    # "tlv": a new TL-Verilog file at tlv_path, re-run steps 2 to 4.
    action: str = "none"
    match_lines: list = field(default_factory=list)
    tlv_path: str = ""
    notes: str = ""


def run(req: DebugRequest, run_dir: str) -> DebugResult:
    """STUB: records the request and proposes nothing."""
    path = os.path.join(run_dir, "debug_request.json")
    with open(path, "w") as f:
        json.dump(asdict(req), f, indent=2)
    return DebugResult(action="none",
                       notes=f"debug agent is a v1 stub; request saved to {path}")
