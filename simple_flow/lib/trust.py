"""Trust checks for a PASS (run after EQY passed on the flow's own output).

(a) mutation_check: plant 3 bugs in the generated Verilog (lib/mutate.py),
    run the same EQY setup (same match lines, same template) on each mutant.
    A mutant counts as caught only if EQY ran, partitioned (nonzero
    partitions) and a strategy reported FAIL (a counterexample). An EQY or
    SBY error on a mutant is "not caught".
(b) config_check: rerun EQY with module parameters set on both sides
    (chparam -set), one run per configuration, same gate file.
"""

import json
import os

from . import eqy_check, mutate, sandpiper


def mutation_check(run_dir, original, generated, top, match_lines, defines=(), params=(),
                   seed=1, solver=None, recipe=eqy_check.DEFAULT_RECIPE, subdir="mutation"):
    solver = solver or eqy_check.default_solver()
    mdir = os.path.join(run_dir, subdir)
    work = os.path.join(mdir, "work")
    os.makedirs(work, exist_ok=True)

    def elaborates(path):
        """Usable site: Yosys elaborates the mutant AND the mutant is not
        equivalent to the unmutated gate under this parameter set (see
        equivalent()). Decided without looking at gold or EQY results."""
        ok, _ = sandpiper.elaborate(path, top, work, defines)
        return ok and not equivalent(generated, path, top, defines, params)

    results = []
    for m in mutate.make_mutants(generated, mdir, elaborates, seed=seed):
        if "error" in m:
            m["caught"] = False
            results.append(m)
            continue
        eqy_file = os.path.join(mdir, f"check_{m['kind']}.eqy")
        eqy_check.write_eqy(eqy_file, original, m["path"], top, match_lines,
                            solver=solver, defines=defines, params=params, recipe=recipe)
        v = eqy_check.run_eqy(eqy_file, os.path.join(mdir, f"eqy_{m['kind']}"), match_lines)
        m.update({"eqy_pass": v["pass"], "partitions": v["partitions"],
                  "partition_status_counts": v["partition_status_counts"],
                  "caught": (not v["pass"]) and v["partitions"] > 0 and v["counterexample"],
                  "wall_s": v["wall_s"]})
        results.append(m)
    summary = {"caught": sum(1 for r in results if r.get("caught")), "total": len(results),
               "mutants": results}
    with open(os.path.join(mdir, "mutation.json"), "w") as f:
        json.dump(summary, f, indent=2)
    return summary


def equivalent(base_sv, mut_sv, top, defines=(), params=()):
    """True if Yosys proves the two designs equivalent for this parameter
    set (equiv_make + equiv_simple + equiv_induct, both sides flattened).
    Used only to decide whether a mutation site is live: a mutant equal to
    the unmutated gate (dead code, an inactive generate branch, a constant
    parameter ternary arm) can never be caught by any check. This compares
    gate with mutated gate; it never looks at the gold design or at EQY."""
    import subprocess
    dflags = " ".join(f"-D{d}" for d in defines)
    chp = "".join(f"chparam -set {n} {v} {top}; " for n, v in params)

    def load(path, name):
        return (f"read_verilog -sv -formal {dflags} {os.path.abspath(path)}; {chp}"
                f"hierarchy -top {top}; proc; flatten; opt_clean; rename {top} {name}; "
                f"design -stash {name}; ")
    script = (load(base_sv, "gold") + load(mut_sv, "gate")
              + "design -copy-from gold -as gold gold; design -copy-from gate -as gate gate; "
                "equiv_make gold gate equiv; hierarchy -top equiv; async2sync; "
                "equiv_simple -seq 5; equiv_induct -seq 5; equiv_status -assert")
    p = subprocess.run(["yosys", "-q", "-p", script], capture_output=True, text=True,
                       stdin=subprocess.DEVNULL, timeout=300)
    return p.returncode == 0


def parse_params(spec):
    """'W=4,MDU=1' -> [('W','4'), ('MDU','1')]."""
    out = []
    for part in filter(None, (p.strip() for p in spec.split(","))):
        n, _, v = part.partition("=")
        if not n or not v:
            raise ValueError(f"bad parameter setting {part!r} (want NAME=VALUE)")
        out.append((n.strip(), v.strip()))
    return out


def parse_config(spec):
    """'W_4:W=4' or 'RESET_NONE:RESET_STRATEGY="NONE"' -> (name, params).
    'DEFAULT:' (nothing after the colon) is the default parameter values."""
    name, sep, rest = spec.partition(":")
    if not name or not sep:
        raise ValueError(f"bad --config {spec!r} (want NAME:P=V[,P=V] or NAME:)")
    return name, parse_params(rest)


def config_check(run_dir, original, generated, top, match_lines, configs, defines=(),
                 solver=None, recipe=eqy_check.DEFAULT_RECIPE, subdir="configs"):
    """configs: list of (name, params). Returns {name: verdict summary}."""
    solver = solver or eqy_check.default_solver()
    cdir = os.path.join(run_dir, subdir)
    os.makedirs(cdir, exist_ok=True)
    out = {}
    for name, params in configs:
        eqy_file = os.path.join(cdir, f"check_{name}.eqy")
        try:
            eqy_check.write_eqy(eqy_file, original, generated, top, match_lines,
                                solver=solver, defines=defines, params=params, recipe=recipe)
        except ValueError as e:
            out[name] = {"pass": False, "reasons": [str(e)], "params": params}
            continue
        v = eqy_check.run_eqy(eqy_file, os.path.join(cdir, f"eqy_{name}"), match_lines)
        out[name] = {"pass": v["pass"], "partitions": v["partitions"],
                     "partition_status_counts": v["partition_status_counts"],
                     "reasons": v["reasons"], "params": params, "wall_s": v["wall_s"]}
    with open(os.path.join(cdir, "configs.json"), "w") as f:
        json.dump(out, f, indent=2)
    return out
