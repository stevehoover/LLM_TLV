"""Steps 3 and 4: build the .eqy file and run EQY.

Two safety rules (agreed Dec 15 2026):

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

import glob
import os
import re
import shutil
import subprocess
import time

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TEMPLATE = os.path.join(HERE, "templates", "check.eqy")

# A net name or EQY pattern: identifiers, hierarchy dots, bit/array
# brackets, '*' wildcards, EQY backreferences like \2, and escaped-identifier
# backslashes. No whitespace, no section brackets at the start, no '#'.
_NAME = r"[A-Za-z_\\*][A-Za-z0-9_$.\[\]\\*:]*"
MATCH_LINE = re.compile(
    rf"^(?:(?:gold-match|gate-match)\s+{_NAME}(?:\s+{_NAME})?"
    rf"|(?:gold-nomatch|gate-nomatch)\s+{_NAME})$")

STATUS_FILES = ("PASS", "FAIL", "UNKNOWN", "ERROR", "TIMEOUT")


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


def write_eqy(path, gold_sv, gate_sv, top, match_lines, solver="z3", defines=()):
    with open(TEMPLATE) as f:
        tpl = f.read()
    dflags = "".join(f" -D{d}" for d in defines)
    for line in match_lines:  # belt and braces: never write an unchecked line
        if not MATCH_LINE.match(line):
            raise ValueError(f"refusing unchecked match line: {line!r}")
    text = (tpl.replace("@GOLD@", os.path.abspath(gold_sv))
               .replace("@GATE@", os.path.abspath(gate_sv))
               .replace("@TOP@", top)
               .replace("@DEFINES@", dflags)
               .replace("@SOLVER@", solver)
               .replace("@MATCH_LINES@", "\n".join(match_lines)))
    with open(path, "w") as f:
        f.write(text)


def default_solver():
    # smtbmc's default solver is yices; fall back to z3 when yices is absent.
    return "yices" if shutil.which("yices-smt2") else "z3"


def run_eqy(eqy_file, workdir, match_lines=(), timeout=1800):
    """Run EQY and return a verdict dict decided from exit code + files."""
    if os.path.exists(workdir):
        shutil.rmtree(workdir)
    t0 = time.time()
    log_path = workdir + ".log"
    try:
        with open(log_path, "w") as log:
            p = subprocess.run(["eqy", "-d", workdir, eqy_file], stdout=log,
                               stderr=subprocess.STDOUT, timeout=timeout,
                               stdin=subprocess.DEVNULL)
        rc = p.returncode
    except subprocess.TimeoutExpired:
        rc = None
    verdict = read_verdict(workdir, rc, match_lines)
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

    return {"pass": not reasons, "exit_code": rc, "status_files": present,
            "partitions": len(partitions), "failing_partitions": failing,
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
