"""Second checker: whole-module miter proved with ABC dprove.

Used only when EQY times out (simple_flow.py --abc-on-timeout). It is the
recipe measured on the 766-pair benchmark as `abc_dprove_synth`:

- each side is read with SYNTHESIS defined and without -formal (as a
  synthesis tool reads it), then `hierarchy; proc -ifx; flatten;
  memory -nordff; opt_clean; setundef -anyseq`;
- `miter -equiv -flatten`, `setundef -zero -init` (every flop without an
  initial value starts at 0 in BOTH copies), `clk2fflogic`, AIGER, then
  `yosys-abc ... dprove`.

Limits the report must carry (lib/report.py): the zero initial state means
a conversion that changes or adds an initial value can be missed, and the
proof is over the SYNTHESIS branch of any `ifdef SYNTHESIS`. A pass here is
reported as "proved by ABC only", never as a plain pass.
"""

import os
import re
import shutil
import subprocess
import time

from . import eqy_check


def _side(path, top, side, defines, params, renames):
    dflags = "".join(f" -D{d}" for d in ("SYNTHESIS",) + tuple(defines))
    chp = "".join(f"chparam -set {n} {v} {top}\n" for n, v in params)
    ren = "".join(f"{c.strip()}\n" for c in eqy_check.rename_cmds(top, renames).split(";") if c.strip())
    return (f"read_verilog -defer -sv{dflags} {os.path.abspath(path)}\n{chp}"
            f"hierarchy -top {top}\n{ren}"
            f"proc -ifx; flatten; memory -nordff; opt_clean; setundef -anyseq; rename {top} {side}\n"
            f"design -stash {side}\n")


def miter_script(gold, gate, top, defines=(), params=(), renames=()):
    return (_side(gold, top, "gold", defines, params, renames)
            + _side(gate, top, "gate", defines, params, ())
            + "design -copy-from gold -as gold gold\ndesign -copy-from gate -as gate gate\n"
            "miter -equiv -flatten gold gate miter\nhierarchy -top miter\n"
            "setundef -zero -init\nclk2fflogic\nsetundef -undriven -anyseq\n"
            "flatten; techmap; opt -fast; dffunmap; aigmap; opt_clean\n"
            "write_aiger -zinit miter.aig\n")


def read_abc_output(out, rc):
    """PASS / FAIL / UNKNOWN / TIMEOUT from ABC's dprove output (rc None = stopped at the time limit)."""
    if "Networks are equivalent" in out or ("Running CEC" in out and "UNSATISFIABLE" in out):
        return "PASS"
    if ("not equivalent" in out or "NOT EQUIVALENT" in out or "was asserted" in out
            or ("Running CEC" in out and re.search(r"(?<!UN)SATISFIABLE", out))):
        return "FAIL"
    return "TIMEOUT" if rc is None else "UNKNOWN"


def _run(cmd, cwd, timeout, log):
    t0 = time.time()
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout,
                           stdin=subprocess.DEVNULL)
        rc, out = p.returncode, p.stdout + p.stderr
    except subprocess.TimeoutExpired as e:
        rc, out = None, (e.stdout or b"").decode(errors="replace") if isinstance(e.stdout, bytes) else (e.stdout or "")
    with open(os.path.join(cwd, log), "w") as f:
        f.write(out)
    return rc, round(time.time() - t0, 2), out


def available():
    return bool(shutil.which("yosys") and shutil.which("yosys-abc"))


def run_abc(gold, gate, top, workdir, defines=(), params=(), renames=(), timeout=600):
    """Returns {"verdict": PASS|FAIL|UNKNOWN|TIMEOUT|ERROR, "pass": bool, ...}."""
    if os.path.exists(workdir):
        shutil.rmtree(workdir)
    os.makedirs(workdir)
    res = {"checker": "abc_dprove", "read": "SYNTHESIS defined, no -formal",
           "initial_state": "zero for every flop without an initial value", "workdir": workdir}
    if not available():
        return {**res, "verdict": "ERROR", "pass": False, "error": "yosys or yosys-abc not on PATH", "wall_s": 0}
    with open(os.path.join(workdir, "abc.ys"), "w") as f:
        f.write(miter_script(gold, gate, top, defines, params, renames))
    rc, t1, out = _run(["yosys", "-q", "-l", "yosys.log", "abc.ys"], workdir, timeout, "yosys_out.txt")
    if rc != 0:
        err = [l.strip() for l in out.splitlines() if "ERROR" in l][:2]
        return {**res, "verdict": "TIMEOUT" if rc is None else "ERROR", "pass": False, "stage": "yosys",
                "error": "; ".join(err), "wall_s": t1}
    rc, t2, out = _run(["yosys-abc", "-c", "read_aiger miter.aig; strash; print_stats; dprove"],
                       workdir, timeout, "abc_out.txt")
    verdict = read_abc_output(out, rc)
    return {**res, "verdict": verdict, "pass": verdict == "PASS", "exit_code": rc,
            "tail": out.strip().splitlines()[-2:], "wall_s": round(t1 + t2, 2)}
