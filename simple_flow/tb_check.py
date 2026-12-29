#!/usr/bin/env python3
"""Run a project's own testbench on a converted module (lib/tb_step.py).

  python3 simple_flow/tb_check.py --project <dir> --module-file rtl/foo.v
      --top foo --generated <generated.sv> --run-dir <dir>
      --command "make sim" [--pass-regex "ALL PASS"] [--include-dir <dir>]
      [--model sonnet] [--max-rounds 2] [--timeout 120]
      [--editable GLOB ...] [--protect GLOB ...]

The command runs from the root of a copy of the project; exit code 0 (and a
match of --pass-regex, if given) is a pass. Writes <run-dir>/tb_report.json.
The exit code is 1 for tb_fail and 0 for every other status.
"""

import argparse
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from lib import tb_step  # noqa: E402


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--project", required=True)
    ap.add_argument("--module-file", required=True, help="original Verilog file, relative to the project")
    ap.add_argument("--top", required=True)
    ap.add_argument("--generated", required=True)
    ap.add_argument("--run-dir", required=True)
    ap.add_argument("--command", default="")
    ap.add_argument("--pass-regex")
    ap.add_argument("--include-dir")
    ap.add_argument("--model", default="sonnet")
    ap.add_argument("--max-rounds", type=int, default=2)
    ap.add_argument("--timeout", type=int, default=120, help="seconds per simulation")
    ap.add_argument("--max-budget-usd", type=float, help="cap per LLM call")
    ap.add_argument("--editable", action="append", default=[], help="further file the agent may edit")
    ap.add_argument("--protect", action="append", default=[], help="file the agent may not edit")
    args = ap.parse_args()
    with open(os.path.join(HERE, "prompts", "tb_update.md")) as f:
        prompt = f.read()
    rep = tb_step.Step(args.project, args.module_file, args.top, args.generated, args.command, args.run_dir,
                       include_dir=args.include_dir, pass_regex=args.pass_regex, model=args.model,
                       max_rounds=args.max_rounds, timeout=args.timeout, editable=args.editable,
                       protect=args.protect, max_budget_usd=args.max_budget_usd).run(prompt)
    print(json.dumps(rep, indent=1))
    return 1 if rep["status"] == "tb_fail" else 0


if __name__ == "__main__":
    sys.exit(main())
