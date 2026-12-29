#!/usr/bin/env python3
"""Run the simple flow over the serv benchmark set (bench/serv13.tsv).

  python3 simple_flow/bench/run_bench.py --out <dir> [--jobs 4]
      [--modules serv_alu serv_csr ...] [--serv-dir <serv>] [-- <extra simple_flow args>]

Each module runs in <out>/<module>/ with its log in <out>/<module>.log and
gets every configuration from serv13.tsv as a --config. Writes
<out>/SUMMARY.tsv (module, final, calls, cost, wall, partitions, mutation,
configs proven).

--tlv-from <dir>: pass <dir>/<module>/converted.tlv (or the last attempt_N.tlv
when converted.tlv is absent) as --tlv, to rerun from an earlier run.
"""

import argparse
import glob
import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
FLOW = os.path.join(os.path.dirname(HERE), "simple_flow.py")
SERV = os.environ.get("SIMPLE_FLOW_SERV", os.path.expanduser("~/serv"))  # a checkout of stevehoover/serv


def load_set(path=os.path.join(HERE, "serv13.tsv")):
    rows = []
    for line in open(path):
        if line.startswith("#") or not line.strip():
            continue
        parts = line.rstrip("\n").split("\t")
        rows.append({"module": parts[0], "top": parts[1],
                     "configs": parts[2].split() if len(parts) > 2 else []})
    return rows


def summary_row(out, m):
    p = os.path.join(out, m, "summary.json")
    if not os.path.exists(p):
        return [m, "no_summary", "", "", "", "", "", "", "", "", ""]
    s = json.load(open(p))
    mut = s.get("mutation")
    cfg = s.get("configs") or {}
    return [m, s.get("final"), s.get("llm_calls"), s.get("llm_cost_usd"), s.get("wall_s"),
            s.get("eqy_partitions", ""), f"{mut['caught']}/{mut['total']}" if mut else "",
            f"{sum(cfg.values())}/{len(cfg)}" if cfg else "",
            (f"{s['quality']['gate']} tlv_share={s['quality']['tlv_share']} "
             f"verbatim={s['quality']['verbatim_share']}" if s.get("quality") else ""),
            s.get("eqy_recipe", ""),
            ((s.get("provenance") or {}).get("code") or {}).get("commit", "")
            + ("+dirty" if ((s.get("provenance") or {}).get("code") or {}).get("dirty") else "")]


def main():
    argv = sys.argv[1:]
    extra = []
    if "--" in argv:
        i = argv.index("--")
        argv, extra = argv[:i], argv[i + 1:]
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", required=True)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--modules", nargs="*")
    ap.add_argument("--serv-dir", default=SERV)
    ap.add_argument("--tlv-from")
    args = ap.parse_args(argv)
    os.makedirs(args.out, exist_ok=True)
    rows = [r for r in load_set() if not args.modules or r["module"] in args.modules]

    def one(r):
        m = r["module"]
        cmd = [sys.executable, FLOW, "--verilog", f"{args.serv_dir}/tlv/{m}/orig.sv",
               "--top", r["top"], "--out", os.path.join(args.out, m), "--serv-dir", args.serv_dir]
        for c in r["configs"]:
            cmd += ["--config", c]
        if args.tlv_from:
            src = os.path.join(args.tlv_from, m, "converted.tlv")
            if not os.path.exists(src):
                tl = sorted(glob.glob(os.path.join(args.tlv_from, m, "attempt_*.tlv")))
                src = tl[-1] if tl else None
            if not src:
                return m, "no_tlv"
            cmd += ["--tlv", src]
        cmd += extra
        env = dict(os.environ)
        env.pop("ANTHROPIC_API_KEY", None)
        with open(os.path.join(args.out, m + ".log"), "w") as log:
            log.write("$ " + " ".join(cmd) + "\n")
            log.flush()
            p = subprocess.run(cmd, stdout=log, stderr=subprocess.STDOUT, env=env,
                               stdin=subprocess.DEVNULL)
        return m, p.returncode

    with ThreadPoolExecutor(args.jobs) as ex:
        for m, rc in ex.map(one, rows):
            print(m, rc, flush=True)
    with open(os.path.join(args.out, "SUMMARY.tsv"), "w") as f:
        f.write("module\tfinal\tcalls\tcost_usd\twall_s\tpartitions\tmutation\tconfigs"
                "\tquality_gate\trecipe\tcode_commit\n")
        for r in rows:
            f.write("\t".join(str(x) for x in summary_row(args.out, r["module"])) + "\n")
    print(open(os.path.join(args.out, "SUMMARY.tsv")).read())


if __name__ == "__main__":
    main()
