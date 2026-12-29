"""Steps 3 and 4: build the .eqy file and run EQY.

Two safety rules:

1. The mapping LLM call may only contribute match lines. Every line it
   returns is checked against MATCH_LINE; anything else (section headers,
   script commands, strategy edits, comments, prose) is rejected and logged.
   All other .eqy sections come from templates/check.eqy, filled by this code.

2. Pass/fail is decided from EQY's exit code and the status files EQY writes
   in its work directory (PASS / FAIL / UNKNOWN / ERROR / TIMEOUT, and
   strategies/<partition>/<strategy>/status), never by searching EQY's
   printed output. A run that proves zero partitions (empty partition.list)
   is a vacuous proof and counts as a failure.
"""

import fnmatch
import glob
import os
import re
import shutil
import subprocess
import time

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# EQY recipes. "main" is the [script] of the router's fev/fev.eqy on
# origin/main (Steve's recipe, after PR 42) and is the default; "strict" is
# main plus the proposed second PR (read without -formal, memory -nordff,
# clk2fflogic); "prep" is the v1 simple-flow script, kept to compare verdicts.
RECIPES = {"main": os.path.join(HERE, "templates", "check_main.eqy"),
           "strict": os.path.join(HERE, "templates", "check_strict.eqy"),
           "prep": os.path.join(HERE, "templates", "check_prep.eqy")}
# The same elaboration as each recipe's [script], minus setundef, used to
# list the nets EQY will see (for the match-line filter).
RECIPE_ELAB = {"main": "hierarchy -top {top} -check; flatten; proc; clean",
               "strict": "hierarchy -top {top} -check; flatten; proc; memory -nordff; clean",
               "prep": "prep -top {top} -flatten"}
# How each recipe reads a design before RECIPE_ELAB: main reads with -defer
# and elaborates once with the parameters (see templates/check_main.eqy).
RECIPE_READ = {"main": "read_verilog -defer -sv -formal {dflags} {path}; {chp}hierarchy -top {top}; {ren}",
               "strict": "read_verilog -defer -sv {dflags} {path}; {chp}hierarchy -top {top}; {ren}",
               "prep": "read_verilog -sv -formal {dflags} {path}; {chp}"}
# Recipes that read both sides with FORMAL defined (read_verilog -formal).
RECIPE_FORMAL = {"main": True, "strict": False, "prep": True}
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
DEFAULT_RECIPE = "main"

# A net name or EQY pattern: identifiers, hierarchy dots, bit/array
# brackets, '*' wildcards, EQY backreferences like \2, and escaped-identifier
# backslashes. No whitespace, no section brackets at the start, no '#'.
_NAME = r"[A-Za-z_\\*][A-Za-z0-9_$.\[\]\\*:]*"
MATCH_LINE = re.compile(
    rf"^(?:(?:gold-match|gate-match)\s+{_NAME}(?:\s+{_NAME})?"
    rf"|(?:gold-nomatch|gate-nomatch)\s+{_NAME})$")

STATUS_FILES = ("PASS", "FAIL", "UNKNOWN", "ERROR", "TIMEOUT")
# chparam values: integers, sized literals, or a double-quoted word.
PARAM_VALUE = re.compile(r"-?[0-9]+|[0-9]*'[sS]?[bBdDhHoO][0-9a-fA-F_xXzZ]+|\"[A-Za-z0-9_]*\"")


def filter_match_lines(text):
    """Split an LLM reply into (accepted, rejected) match lines."""
    accepted, rejected = [], []
    for raw in text.splitlines():
        line = " ".join(raw.split())
        if not line:
            continue
        if MATCH_LINE.match(line):
            accepted.append(line)
        else:
            rejected.append(raw)
    return accepted, rejected


def parse_renames(specs):
    """['i_clk=clk', ...] -> [('i_clk', 'clk'), ...]. Plain identifiers only,
    each old and each new name at most once."""
    out = []
    for spec in specs:
        old, sep, new = spec.partition("=")
        if not sep or not IDENT.fullmatch(old) or not IDENT.fullmatch(new) or old == new:
            raise ValueError(f"bad port rename {spec!r} (want OLD=NEW, identifiers)")
        out.append((old, new))
    olds, news = [o for o, _ in out], [n for _, n in out]
    if len(set(olds)) != len(olds) or len(set(news)) != len(news) or set(olds) & set(news):
        raise ValueError(f"port renames must be one to one: {specs}")
    return out


def rename_cmds(top, renames):
    """Yosys commands that rename ports of the elaborated `top` (gold only).
    `rename` fails if OLD does not exist or NEW is taken, so a rename can
    never merge two signals or silently do nothing."""
    if not renames:
        return ""
    return f"cd {top}; " + "".join(f"rename {o} {n}; " for o, n in renames) + "cd ..; "


def read_script(sv_path, top, defines=(), params=(), recipe=DEFAULT_RECIPE, renames=()):
    """Yosys commands that read and (for main) elaborate one side the way
    the EQY file does, ending in '; ' so RECIPE_ELAB can follow."""
    if renames and recipe not in ("main", "strict"):
        raise ValueError("port renames are supported with recipes main and strict only")
    return RECIPE_READ[recipe].format(
        dflags=" ".join(f"-D{d}" for d in defines), path=os.path.abspath(sv_path), top=top,
        chp="".join(f"chparam -set {n} {v} {top}; " for n, v in params),
        ren=rename_cmds(top, renames))


def top_ports(sv_path, top, defines=(), params=(), recipe=DEFAULT_RECIPE, renames=()):
    """Port names of `top` in sv_path. Returns a set, or raises RuntimeError
    if Yosys cannot read the file."""
    return design_names(sv_path, top, defines, params, recipe, renames)[0]


def design_names(sv_path, top, defines=(), params=(), recipe=DEFAULT_RECIPE, renames=()):
    """(ports, nets) of `top` after the recipe's elaboration, as EQY sees
    them, read with Yosys write_json. Yosys-internal names are left out."""
    import json
    import tempfile
    with tempfile.TemporaryDirectory() as d:
        out = os.path.join(d, "ports.json")
        script = (read_script(sv_path, top, defines, params, recipe, renames)
                  + f"{RECIPE_ELAB[recipe].format(top=top)}; write_json {out}")
        p = subprocess.run(["yosys", "-q", "-p", script], capture_output=True, text=True,
                           stdin=subprocess.DEVNULL, timeout=120)
        if p.returncode != 0 or not os.path.exists(out):
            raise RuntimeError(f"yosys could not list ports of {top} in {sv_path}:\n{p.stderr[-2000:]}")
        with open(out) as f:
            data = json.load(f)
    mods = data.get("modules", {})
    mod = mods.get(top) or next((m for k, m in mods.items() if k.endswith(top)), None)
    if mod is None:
        raise RuntimeError(f"module {top} not in yosys JSON for {sv_path}")
    nets = {n for n in mod.get("netnames", {}) if not n.startswith("$")}
    return set(mod.get("ports", {}).keys()), nets


def _base(name):
    """Net name without a bit/range select and without a leading escape."""
    return name.lstrip("\\").split("[", 1)[0]


def _hits_port(name, ports):
    base = _base(name)
    if "*" in base:
        return any(fnmatch.fnmatchcase(p, base) for p in ports)
    return base in ports


def drop_port_lines(lines, gold_ports, gate_ports, gold_nets=None, gate_nets=None):
    """EQY already pairs top-level ports by name. A match line that names a
    port on either side conflicts with that pairing (EQY partition error
    'conflicting matches for gold bit'), and a nomatch line on a port would
    take an interface signal out of the comparison. Drop both kinds.

    With gold_nets/gate_nets: EQY also pairs any internal net whose name
    exists on both sides. A match line that pairs gold net X with a gate net
    other than X, while the gate also has a net X (or the reverse), conflicts
    the same way; drop it and leave EQY's own by-name pairing, which EQY
    then has to prove like any other.
    Also with net lists: a line naming a net that exists on neither the
    port list nor the net list of its side is stale (EQY would ignore it
    with a warning) and is dropped.
    Returns (kept, dropped) where dropped is a list of (line, reason)."""
    kept, dropped = [], []
    for line in lines:
        words = line.split()
        kind, names = words[0], words[1:]
        if kind == "gold-match":
            sides = [(names[0], gold_ports, "gold")] + ([(names[1], gate_ports, "gate")] if len(names) > 1 else [])
        elif kind == "gate-match":
            sides = [(names[0], gate_ports, "gate")] + ([(names[1], gold_ports, "gold")] if len(names) > 1 else [])
        elif kind == "gold-nomatch":
            sides = [(names[0], gold_ports, "gold")]
        else:
            sides = [(names[0], gate_ports, "gate")]
        hit = [f"{side} name {n} is a top-level port" for n, ports, side in sides if _hits_port(n, ports)]
        if not hit and kind in ("gold-match", "gate-match") and len(names) == 2 \
                and gold_nets is not None and gate_nets is not None:
            g, t = (names if kind == "gold-match" else names[::-1])
            gb, tb = _base(g), _base(t)
            if "*" not in gb + tb and "\\" not in gb + tb and gb != tb:
                if gb in gate_nets:
                    hit.append(f"gate also has a net named {gb}; EQY pairs it with gold {gb} by name")
                if tb in gold_nets:
                    hit.append(f"gold also has a net named {tb}; EQY pairs it with gate {tb} by name")
        if not hit and gold_nets is not None and gate_nets is not None:
            # A line naming a net that does not exist on its side resolves to
            # nothing in EQY (it only warns). Drop it here, logged, so the
            # "no match line resolved" vacuity rule judges real lines only.
            # Wildcards and escaped names are left to EQY.
            if kind in ("gold-match", "gate-match") and len(names) == 1:
                checks = [(names[0], gold_nets, gold_ports, "gold"), (names[0], gate_nets, gate_ports, "gate")]
            else:
                checks = [(n, gold_nets if side == "gold" else gate_nets, ports, side)
                          for n, ports, side in sides]
            for n, nets, ports, side in checks:
                # Only a trailing bit/range select is stripped: a scope like
                # L1_DEFAULT_Csr[0].x is part of the flattened net name.
                full = n.lstrip("\\")
                b = re.sub(r"\[[^\[\]]*\]$", "", full)
                if "*" not in full and "\\" not in n and not ({full, b} & (nets | ports)):
                    hit.append(f"stale: {side} has no net named {b}")
        if hit:
            dropped.append((line, "; ".join(hit)))
        else:
            kept.append(line)
    return kept, dropped


def write_eqy(path, gold_sv, gate_sv, top, match_lines, solver="z3", defines=(), params=(),
              recipe=DEFAULT_RECIPE, renames=()):
    """params: (name, value) pairs applied with `chparam -set` to both sides
    before elaboration. value is written verbatim (quote strings: '"NONE"').
    renames: (old, new) gold port renames (parse_renames), recipe main only."""
    with open(RECIPES[recipe]) as f:
        tpl = f.read()
    dflags = "".join(f" -D{d}" for d in defines)
    for line in match_lines:  # belt and braces: never write an unchecked line
        if not MATCH_LINE.match(line):
            raise ValueError(f"refusing unchecked match line: {line!r}")
    for n, v in params:
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", n) or not PARAM_VALUE.fullmatch(v):
            raise ValueError(f"refusing parameter {n}={v!r}")
    for o, n in renames:
        if not IDENT.fullmatch(o) or not IDENT.fullmatch(n):
            raise ValueError(f"refusing port rename {o}={n}")
    if renames and "@GOLD_RENAMES@" not in tpl:
        raise ValueError(f"recipe {recipe} does not support port renames")
    chp = "".join(f"chparam -set {n} {v} {top}\n" for n, v in params)
    ren = "".join(f"{c.strip()}\n" for c in rename_cmds(top, renames).split(";") if c.strip())
    text = (tpl.replace("@GOLD@", os.path.abspath(gold_sv))
               .replace("@GATE@", os.path.abspath(gate_sv))
               .replace("@TOP@", top)
               .replace("@DEFINES@", dflags)
               .replace("@PARAMS@\n", chp)
               .replace("@GOLD_RENAMES@\n", ren)
               .replace("@SOLVER@", solver)
               .replace("@MATCH_LINES@", "\n".join(match_lines)))
    with open(path, "w") as f:
        f.write(text)


def default_solver():
    # smtbmc's default solver is yices; fall back to z3 when yices is absent.
    return "yices" if shutil.which("yices-smt2") else "z3"


def descendants(pid):
    """Live descendant pids of pid. EQY and SBY start solver processes in
    their own process groups, so killing EQY's group alone leaves solvers
    running after a timeout."""
    out = subprocess.run(["ps", "-Ao", "pid=,ppid="], capture_output=True, text=True).stdout
    kids = {}
    for line in out.splitlines():
        a = line.split()
        if len(a) == 2:
            kids.setdefault(int(a[1]), []).append(int(a[0]))
    found, todo = [], [pid]
    while todo:
        for c in kids.get(todo.pop(), []):
            found.append(c)
            todo.append(c)
    return found


def kill_tree(p):
    import signal
    pids = descendants(p.pid) + [p.pid]
    for sig in (signal.SIGTERM, signal.SIGKILL):
        for pid in pids:
            try:
                os.kill(pid, sig)
            except ProcessLookupError:
                pass
        try:
            p.wait(timeout=5)
        except subprocess.TimeoutExpired:
            pass
        pids = [x for x in pids if x != p.pid or p.poll() is None]


def run_eqy(eqy_file, workdir, match_lines=(), timeout=1800):
    """Run EQY and return a verdict dict decided from exit code + files.
    verdict["timed_out"] is True when EQY was stopped at `timeout` seconds."""
    if os.path.exists(workdir):
        shutil.rmtree(workdir)
    t0 = time.time()
    log_path = workdir + ".log"
    with open(log_path, "w") as log:
        p = subprocess.Popen(["eqy", "-d", workdir, eqy_file], stdout=log, stderr=subprocess.STDOUT,
                             stdin=subprocess.DEVNULL, start_new_session=True)
        try:
            rc = p.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            rc = None
            kill_tree(p)
    verdict = read_verdict(workdir, rc, match_lines)
    verdict["timed_out"] = rc is None
    verdict["wall_s"] = round(time.time() - t0, 2)
    verdict["log"] = log_path
    return verdict


def read_verdict(workdir, rc, match_lines=()):
    present = [s for s in STATUS_FILES if os.path.exists(os.path.join(workdir, s))]
    partitions = []
    plist = os.path.join(workdir, "partition.list")
    if os.path.exists(plist):
        with open(plist) as f:
            partitions = [l.split()[1] for l in f if l.strip() and len(l.split()) > 1]

    part_status = {}
    for path in glob.glob(os.path.join(workdir, "strategies", "*", "*", "status")):
        part = path.split(os.sep)[-3]
        with open(path) as f:
            words = f.read().split()
        part_status.setdefault(part, []).append(words[0] if words else "")

    unresolved = unresolved_match_lines(workdir, match_lines)

    reasons = []
    if rc is None:
        reasons.append("EQY timed out")
    elif rc != 0:
        reasons.append(f"EQY exit code {rc}")
    if present != ["PASS"]:
        reasons.append(f"EQY status files present: {present or 'none'}")
    if not partitions:
        reasons.append("partition.list is empty: zero partitions proved (vacuous)")
    failing = sorted(p for p in set(partitions) | set(part_status)
                     if "PASS" not in part_status.get(p, []))
    if failing:
        reasons.append(f"partitions without a PASS strategy: {failing}")
    if unresolved["lines"] and len(unresolved["unresolved"]) == len(unresolved["lines"]):
        reasons.append("no match line resolved to a net (match list constrained nothing)")

    counts = {}
    for p in set(partitions) | set(part_status):
        st = part_status.get(p) or ["NONE"]
        best = "PASS" if "PASS" in st else ("FAIL" if "FAIL" in st else st[0] or "NONE")
        counts[best] = counts.get(best, 0) + 1

    return {"pass": not reasons, "exit_code": rc, "status_files": present,
            "partitions": len(partitions), "failing_partitions": failing,
            "partition_status_counts": counts,
            # A counterexample was found (a strategy reported FAIL), as opposed
            # to an EQY/SBY error. Used by the mutation check.
            "counterexample": counts.get("FAIL", 0) > 0,
            "match_lines_total": len(unresolved["lines"]),
            "match_lines_unresolved": unresolved["unresolved"], "reasons": reasons}


def unresolved_match_lines(workdir, ours=()):
    """From EQY's matched.ids: each '# [pattern] <line>' header is followed by
    the net pairs it matched. A header with no pairs resolved to nothing.
    Only our own match lines are counted; EQY appends an implicit
    'gold-match *' line of its own."""
    path = os.path.join(workdir, "matched.ids")
    lines, unresolved = [], []
    if not os.path.exists(path):
        return {"lines": lines, "unresolved": unresolved}
    cur, hits = None, 0
    with open(path) as f:
        for raw in f:
            if raw.startswith("# ["):
                if cur is not None and hits == 0:
                    unresolved.append(cur)
                cur = raw.split("] ", 1)[1].strip() if "] " in raw else raw.strip()
                lines.append(cur)
                hits = 0
            elif raw.strip():
                hits += 1
    if cur is not None and hits == 0:
        unresolved.append(cur)
    ours = set(ours)
    lines = [l for l in lines if l in ours]
    unresolved = [l for l in unresolved if l in ours]
    return {"lines": lines, "unresolved": unresolved}
