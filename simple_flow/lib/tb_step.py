"""Testbench step: run the project's own testbench on the converted module.

The testbench command runs on (1) an untouched copy of the project and (2) a
copy whose original module file holds the SandPiper-generated Verilog. If (2)
does not pass, `claude -p` may edit testbench and build files (at most
`max_rounds` times). The agent has Read, Glob, Grep and Edit only, and Edit
only on the exact files that `editable_files` lists. It never decides pass:
the flow checks every change, rebuilds a clean copy and reruns the command.

A round is discarded if
  - a file that is not editable was created, changed or deleted;
  - a read outside the sandbox succeeded;
  - an edit adds prints, removes checks, changes a literal or comparison in a
    testbench source, or defines the converted module again (`edit_problems`);
  - the edited testbench still passes on a deliberately broken copy of the
    converted module, the "canary" (all outputs inverted).

Every simulation runs in its own fresh copy, so no old build output is reused.
The real project directory is only read.
"""

import difflib
import fnmatch
import json
import os
import re
import shutil
import signal
import subprocess
import time
from collections import Counter

from . import llm
from .debug_agent import audit_transcript, changed, snapshot

TOOLS = "Read,Edit,Glob,Grep"
TB_DIRS = {"bench", "tb", "test", "tests", "testbench", "sim", "verif", "dv"}
SOURCE_EXT = (".v", ".sv", ".vh", ".svh", ".cpp", ".cc", ".h", ".py")
BUILD_EXT = (".f", ".fl", ".vc", ".mk", ".sh", ".core", ".tcl", ".scr", ".do")
TB_NAMES = ("*_tb.*", "tb_*.*", "*testbench*.*")
BUILD_NAMES = ("Makefile", "makefile", "GNUmakefile", "CMakeLists.txt")

PRINT = re.compile(r"\$[fs]?(?:display|write|strobe|monitor)[bho]?\b|\$(?:info|system|readmem[bh])\b"
                   r"|\b(?:echo|printf|puts|print|cout|cat|tee|force|git|curl)\b")
CHECK = re.compile(r"\$(?:error|fatal|stop|finish)\b|\bassert\b|\bexit\b|\bset -e")
LITERAL = re.compile(r"\"[^\"\n]*\"|(?<![\w$'])\d[\w']*|'[bdhoBDHO]\w+|[=!]==?|[<>]=?")
COMMENT = re.compile(r"//[^\n]*|/\*.*?\*/", re.S)

# Lines left out of the second output comparison: SandPiper's own $info
# message about its header, and Icarus' scope line that follows it.
NOISE = re.compile(r"SandPiper configuration:|^\s*During elaboration\s+Scope:")


def is_build_file(rel):
    return os.path.basename(rel) in BUILD_NAMES or rel.endswith(BUILD_EXT)


def editable_files(project, module_file, extra=(), protect=()):
    """Testbench and build files of the project; everything else is read-only."""
    out = []
    for rel in sorted(snapshot(project)):
        parts, name = rel.split(os.sep), os.path.basename(rel)
        tb = rel.endswith(SOURCE_EXT) and (
            TB_DIRS & {p.lower() for p in parts[:-1]} or any(fnmatch.fnmatch(name, p) for p in TB_NAMES))
        ok = tb or is_build_file(rel) or any(fnmatch.fnmatch(rel, p) for p in extra)
        if ok and ".git" not in parts and rel != module_file and not any(fnmatch.fnmatch(rel, p) for p in protect):
            out.append(rel)
    return out


def edit_problems(rel, old, new, top):
    """Reasons why an edit of an editable file is not acceptable."""
    def count(rx, text):
        return Counter(rx.findall(text))
    bad = []
    if count(PRINT, new) - count(PRINT, old):
        bad.append(f"{rel}: adds a print, force or shell output command")
    if count(CHECK, old) - count(CHECK, new):
        bad.append(f"{rel}: removes a check, $finish or exit")
    if re.search(r"\bmodule\s+" + re.escape(top) + r"\b", new):
        bad.append(f"{rel}: defines module {top}")
    if is_build_file(rel):
        if re.search(r"\|\|\s*(true|:)", new) and not re.search(r"\|\|\s*(true|:)", old):
            bad.append(f"{rel}: hides a command failure")
    else:
        def literals(text):
            text = COMMENT.sub("", text)
            return count(LITERAL, "\n".join(l for l in text.splitlines() if "include" not in l))
        if literals(old) != literals(new):
            bad.append(f"{rel}: changes a literal or a comparison")
    return bad


def make_canary(verilog, top):
    """The module with every directly assigned output inverted, or None."""
    m = re.search(r"\bmodule\s+" + re.escape(top) + r"\b.*?\bendmodule\b", verilog, re.S)
    if not m:
        return None
    body, n = m.group(0), 0
    for name in re.findall(r"\boutput\s+(?:wire|logic|reg)?\s*(?:signed\s*)?(?:\[[^\]]*\]\s*)*(\w+)", body):
        body, k = re.subn(r"(\bassign\s+" + name + r"\s*=)([^;]*);", r"\1 ~(\2);", body)
        n += k
    return verilog[:m.start()] + body + verilog[m.end():] if n else None


def run_command(command, cwd, log, timeout):
    """Run in its own process group; stdout and stderr go to `log`."""
    t0 = time.time()
    with open(log, "wb") as f:
        p = subprocess.Popen(command, shell=True, cwd=cwd, stdout=f, stderr=subprocess.STDOUT,
                             stdin=subprocess.DEVNULL, start_new_session=True)
        try:
            rc = p.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(p.pid, signal.SIGKILL)
            p.wait()
            rc = None
    return rc, round(time.time() - t0, 2)


def compare_output(a, b):
    """Exact comparison, then one without NOISE lines; reports what was removed."""
    def split(text):
        lines = text.splitlines()
        return [l for l in lines if not NOISE.search(l)], [l for l in lines if NOISE.search(l)]
    (ka, ra), (kb, rb) = split(a), split(b)
    return {"identical_exact": a == b, "identical_after_noise_removed": ka == kb,
            "removed_from_baseline": ra, "removed_from_final": rb,
            "diff": [] if ka == kb else list(difflib.unified_diff(ka, kb, "baseline", "final", lineterm="", n=0))[:40]}


def read(path):
    with open(path, errors="replace") as f:
        return f.read()


class Step:
    def __init__(self, project, module_file, top, generated, command, run_dir, *, include_dir=None,
                 pass_regex=None, model="sonnet", max_rounds=2, timeout=120, editable=(), protect=(),
                 max_budget_usd=None):
        self.project, self.run_dir = os.path.realpath(project), os.path.realpath(run_dir)
        self.module_file, self.top = os.path.normpath(module_file), top
        self.generated, self.include_dir = generated, include_dir
        self.command, self.pass_regex, self.timeout = command, pass_regex, timeout
        self.model, self.max_rounds, self.max_budget_usd = model, max_rounds, max_budget_usd
        self.extra, self.protect = editable, protect
        self.edits = {}  # accepted agent edits: {relative path: new text}

    def tree(self, name, design=None, edits=None):
        """A fresh copy of the project, with the converted module and edits."""
        dst = os.path.join(self.run_dir, name)
        shutil.rmtree(dst, ignore_errors=True)
        shutil.copytree(self.project, dst, ignore=shutil.ignore_patterns(".git"), ignore_dangling_symlinks=True)
        if design is not None:
            target = os.path.join(dst, self.module_file)
            with open(target, "w") as f:
                f.write(design)
            for inc in sorted(os.listdir(self.include_dir)) if self.include_dir else []:
                out = os.path.join(os.path.dirname(target), inc)
                if inc.endswith((".vh", ".svh", "_gen.sv", "_gen.v")) and not os.path.exists(out):
                    shutil.copy(os.path.join(self.include_dir, inc), out)
        for rel, text in (edits or {}).items():
            with open(os.path.join(dst, rel), "w") as f:
                f.write(text)
        return dst

    def simulate(self, name, design=None, edits=None):
        log = os.path.join(self.run_dir, name + ".log")
        rc, wall = run_command(self.command, self.tree(name, design, edits), log, self.timeout)
        found = None if not self.pass_regex else bool(re.search(self.pass_regex, read(log)))
        return {"pass": rc == 0 and found is not False, "exit_code": rc, "timed_out": rc is None,
                "pattern_found": found, "wall_s": wall, "log": log}

    def agent_round(self, n, design, allowed, prompt, last_log, note):
        """One agent call. Returns (edits or None, record)."""
        box = self.tree(f"agent_round_{n}", design, self.edits)
        before = snapshot(box)
        text = prompt
        for key, val in {"TOP": self.top, "MODULE_FILE": self.module_file, "COMMAND": self.command, "NOTE": note,
                         "EDITABLE": "\n".join(f"- `{r}`" for r in allowed),
                         "BASELINE_LOG": read(os.path.join(self.run_dir, "baseline.log"))[-4000:],
                         "SWAPPED_LOG": read(last_log)[-8000:]}.items():
            text = text.replace("{" + key + "}", val)
        transcript = os.path.join(self.run_dir, f"tb_transcript_{n}.jsonl")
        rules = ["Read(./**)", "Glob(./**)", "Grep(./**)"] + [f"Edit(./{r})" for r in allowed]
        rec = {"round": n, "outcome": "discarded", "changed_files": [], "reasons": []}
        try:
            reply, _ = llm.call(text, system="You are a hardware verification engineer. Work only inside the "
                                "current directory and do not try to run any program.", model=self.model,
                                run_dir=self.run_dir, label=f"tb_update_{n}", tools=TOOLS, allowed_tools=rules,
                                cwd=box, max_budget_usd=self.max_budget_usd, transcript=transcript)
        except llm.LLMError as e:
            rec.update(outcome="call_failed", reasons=[str(e)])
            return None, rec
        rec["reply"] = reply.strip()[-1500:]
        rec["changed_files"] = diff = changed(before, snapshot(box))
        outside, rec["outside_denied"] = audit_transcript(transcript, box)
        if outside:
            rec["reasons"].append(f"read outside the sandbox: {outside}")
        rec["reasons"] += [f"{r}: not a testbench or build file" for r in diff if r not in allowed]
        if rec["reasons"]:
            return None, rec
        edits = dict(self.edits)
        for rel in diff:
            edits[rel] = read(os.path.join(box, rel))
            rec["reasons"] += edit_problems(rel, read(os.path.join(self.project, rel)), edits[rel], self.top)
        if rec["reasons"]:
            return None, rec
        rec["outcome"] = "accepted" if diff else "no_change"
        return (edits if diff else None), rec

    def run(self, prompt):
        t0 = time.time()
        os.makedirs(self.run_dir, exist_ok=True)
        rep = {"status": "tb_not_run", "top": self.top, "module_file": self.module_file, "command": self.command,
               "pass_regex": self.pass_regex, "generated": self.generated, "baseline": None,
               "swapped_before_edit": None, "final": None, "canary": None, "rounds_used": 0, "rounds": [],
               "changed_files": [], "output_vs_baseline": None}
        if self.command:
            if self.project in self.command:
                raise ValueError("the command must use paths relative to the project root")
            before = snapshot(self.project)
            self._run(rep, prompt)
            rep["project_untouched"] = snapshot(self.project) == before
        rep["wall_s"] = round(time.time() - t0, 2)
        with open(os.path.join(self.run_dir, "tb_report.json"), "w") as f:
            json.dump(rep, f, indent=2)
        return rep

    def _run(self, rep, prompt):
        rep["baseline"] = self.simulate("baseline")
        if not rep["baseline"]["pass"]:
            rep.update(status="tb_baseline_fail", message="baseline does not pass, step skipped")
            return
        design = read(self.generated)
        canary = make_canary(design, self.top)
        allowed = editable_files(self.project, self.module_file, self.extra, self.protect)
        final = rep["swapped_before_edit"] = self.simulate("swapped", design)
        note = ""
        while not final["pass"] and rep["rounds_used"] < self.max_rounds:
            n = rep["rounds_used"] = rep["rounds_used"] + 1
            edits, rec = self.agent_round(n, design, allowed, prompt, final["log"], note)
            rep["rounds"].append(rec)
            if rec["outcome"] == "call_failed":
                break
            if edits is None:
                note = f"Round {n} had no effect ({rec['outcome']}): {'; '.join(rec['reasons'])}"
                continue
            result = self.simulate(f"after_round_{n}", design, edits)
            if result["pass"] and canary:
                rep["canary"] = self.simulate("canary", canary, edits)
                if rep["canary"]["pass"]:
                    rec.update(outcome="discarded", reasons=["edited testbench passes on a broken design"])
                    note = f"Round {n} was discarded: the edited testbench no longer detects a broken design."
                    continue
            self.edits, final, note = edits, result, f"The edits of round {n} are kept in the files."
        rep["final"] = final
        if final["pass"]:
            rep["status"] = "tb_pass_after_update" if self.edits else "tb_pass"
            if canary and not self.edits:
                rep["canary"] = self.simulate("canary", canary)
        else:
            rep["status"] = "tb_fail"
        # False: the testbench also passes with the module's outputs inverted,
        # so a pass says nothing about the module. None: no canary was run.
        rep["testbench_sees_module"] = None if not rep["canary"] else not rep["canary"]["pass"]
        rep["changed_files"] = sorted(self.edits)
        with open(os.path.join(self.run_dir, "tb_changes.diff"), "w") as f:
            for rel, text in sorted(self.edits.items()):
                f.writelines(difflib.unified_diff(read(os.path.join(self.project, rel)).splitlines(True),
                                                  text.splitlines(True), "a/" + rel, "b/" + rel))
        rep["output_vs_baseline"] = compare_output(read(rep["baseline"]["log"]), read(final["log"]))
