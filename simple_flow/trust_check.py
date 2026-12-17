#!/usr/bin/env python3
"""Run the trust checks on an existing run directory, with no LLM calls.

Uses <run_dir>/original.sv, generated.sv and match_lines.eqy (lines naming a
top-level port are dropped first, as the flow now does). Reruns the main EQY
check, then the mutation check (3 planted bugs must each FAIL) and one EQY run
per --config. Writes <run_dir>/trust.json.

  python3 simple_flow/trust_check.py --run-dir <dir> --top <module>
      [--config NAME:P=V[,P=V] ...] [--define NAME ...] [--mutation-seed 1]
"""

import argparse
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from lib import eqy_check, quality, soundness, trust  # noqa: E402
from simple_flow import tool_path  # noqa: E402


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--run-dir", required=True)
    ap.add_argument("--top", required=True)
    ap.add_argument("--config", action="append", default=[])
    ap.add_argument("--define", action="append", default=[])
    ap.add_argument("--mutation-seed", type=int, default=1)
    ap.add_argument("--recipe", choices=sorted(eqy_check.RECIPES), default=eqy_check.DEFAULT_RECIPE)
    ap.add_argument("--no-trust", action="store_true", help="main EQY check only")
    args = ap.parse_args()
    tool_path()

    d = os.path.abspath(args.run_dir)
    original, generated = os.path.join(d, "original.sv"), os.path.join(d, "generated.sv")
    # The match lines that belong to generated.sv: those of the last EQY
    # step that passed (a debug round writes match_lines_debug_<N>.eqy).
    ml = "match_lines.eqy"
    sp = os.path.join(d, "summary.json")
    if os.path.exists(sp):
        with open(sp) as f:
            steps = json.load(f).get("steps", [])
        passed = [x["step"] for x in steps if x["step"].startswith("eqy") and x.get("outcome") == "pass"]
        if passed and os.path.exists(os.path.join(d, f"match_lines{passed[-1][3:]}.eqy")):
            ml = f"match_lines{passed[-1][3:]}.eqy"
    with open(os.path.join(d, ml)) as f:
        lines, _ = eqy_check.filter_match_lines(f.read())
    raw_lines = list(lines)
    gold = eqy_check.design_names(original, args.top, args.define, recipe=args.recipe)
    gate = eqy_check.design_names(generated, args.top, args.define, recipe=args.recipe)
    lines, dropped = eqy_check.drop_port_lines(lines, gold[0], gate[0], gold[1], gate[1])

    tdir = os.path.join(d, f"trust_{args.recipe}")
    os.makedirs(tdir, exist_ok=True)
    eqy_file = os.path.join(tdir, "check.eqy")
    eqy_check.write_eqy(eqy_file, original, generated, args.top, lines,
                        solver=eqy_check.default_solver(), defines=args.define,
                        recipe=args.recipe)
    v = eqy_check.run_eqy(eqy_file, os.path.join(tdir, "eqy_out"), lines)
    out = {"recipe": args.recipe, "match_lines_file": ml, "eqy_pass": v["pass"], "partitions": v["partitions"], "reasons": v["reasons"],
           "dropped_lines": [l for l, _ in dropped]}
    out["clock_check"] = soundness.clock_check(original, generated, args.top, args.define)
    tlv = os.path.join(d, "converted.tlv")
    out["directive_check"] = soundness.directive_check(
        open(tlv).read() if os.path.exists(tlv) else "", open(generated).read())
    if os.path.exists(tlv):
        with open(tlv) as f:
            out["quality"] = quality.measure(f.read(), open(original).read())
    if v["pass"] and not args.no_trust:
        m = trust.mutation_check(tdir, original, generated, args.top, lines,
                                 defines=args.define, seed=args.mutation_seed,
                                 recipe=args.recipe)
        out["mutation"] = {"caught": m["caught"], "total": m["total"],
                           "mutants": [{k: r.get(k) for k in ("kind", "line", "before", "after",
                                                               "caught", "partition_status_counts",
                                                               "error", "sites", "fallback")} for r in m["mutants"]]}
        if args.config:
            res = trust.config_check(tdir, original, generated, args.top, raw_lines,
                                     [trust.parse_config(c) for c in args.config],
                                     defines=args.define, recipe=args.recipe, refilter=True)
            out["configs"] = {n: {"pass": r["pass"], "partitions": r.get("partitions"),
                                  "reasons": r["reasons"], "dropped_lines": r.get("dropped_lines")}
                              for n, r in res.items()}
    with open(os.path.join(d, f"trust_{args.recipe}.json"), "w") as f:
        json.dump(out, f, indent=2)
    print(json.dumps({k: v for k, v in out.items() if k != "reasons"}, indent=1)[:3000])
    return 0


if __name__ == "__main__":
    sys.exit(main())
