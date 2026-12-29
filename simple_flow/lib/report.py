"""Final user report (report.md in the run directory).

It states what the result rests on and what it does not cover, so a pass is
never read as more than it is:

- which preprocessor branches the proof read. Yosys defines FORMAL with
  `read_verilog -formal` (recipes main and prep) and SYNTHESIS without it
  (recipe strict), and YOSYS always. Code under the other branch of an
  `ifdef on one of those macros was not part of the proof;
- a pass that rests on ABC alone (EQY timed out);
- checks that were skipped;
- the project testbench step (lib/tb_step.py), when it ran.
"""

import os
import re

from . import eqy_check

DIRECTIVE = re.compile(r"`(ifdef|ifndef|elsif)\s+([A-Za-z_][A-Za-z0-9_$]*)")


def _strip_comments(text):
    text = re.sub(r"/\*.*?\*/", "", text, flags=re.S)
    return re.sub(r"//[^\n]*", "", text)


def directive_macros(verilog_text):
    """{macro: [line numbers]} for every `ifdef / `ifndef / `elsif in the text."""
    out = {}
    for i, line in enumerate(_strip_comments(verilog_text).splitlines(), 1):
        for _, macro in DIRECTIVE.findall(line):
            out.setdefault(macro, []).append(i)
    return out


def proof_defines(recipe, defines=()):
    """Macros defined while the proof read the design."""
    auto = {"FORMAL"} if eqy_check.RECIPE_FORMAL.get(recipe, True) else {"SYNTHESIS"}
    return auto | {"YOSYS"} | {d.split("=", 1)[0] for d in defines}


def preprocessor_notes(verilog_text, recipe, defines=()):
    """One line per macro used in the original's conditionals: which branch was proved."""
    on = proof_defines(recipe, defines)
    notes = []
    for macro, lines in sorted(directive_macros(verilog_text).items()):
        where = "line " + ", ".join(str(n) for n in lines[:8]) + (" ..." if len(lines) > 8 else "")
        if macro in on:
            notes.append(f"`{macro}` was defined during the proof ({where}): the code used when "
                         f"`{macro}` is NOT defined was not verified.")
        else:
            notes.append(f"`{macro}` was not defined during the proof ({where}): the code used when "
                         f"`{macro}` IS defined was not verified.")
    return notes


def build(summary, original_text, top=""):
    recipe = summary.get("eqy_recipe", eqy_check.DEFAULT_RECIPE)
    final = summary.get("final") or "not finished"
    eqy = next((s for s in reversed(summary.get("steps", [])) if s.get("step", "").startswith("eqy")), None)
    abc = (eqy or {}).get("abc")
    L = [f"# Conversion report{': ' + top if top else ''}", "", f"Result: **{final}**", "", "## What was checked", ""]
    if eqy:
        how = "passed" if eqy.get("pass") and not abc else ("timed out" if eqy.get("timed_out") else "did not pass")
        L.append(f"- Formal equivalence (EQY, recipe `{recipe}`): {how}; {eqy.get('partitions', 0)} partitions, "
                 f"{eqy.get('match_lines_total', 0)} match line(s), {eqy.get('wall_s', '?')} s.")
    else:
        L.append("- Formal equivalence (EQY): not reached.")
    if abc:
        L.append(f"- ABC dprove after the EQY timeout: {abc.get('verdict')} in {abc.get('wall_s', '?')} s.")
    cc = summary.get("clock_check")
    if cc is not None:
        L.append(f"- Clock check (every flop uses a clock the original uses): {'pass' if cc.get('pass') else 'FAIL'}.")
    mu = summary.get("mutation")
    if mu:
        L.append(f"- Mutation check: {mu.get('caught')} of {mu.get('total')} planted bugs caught.")
    cf = summary.get("configs")
    if cf:
        L.append(f"- Parameter configurations: {sum(bool(v) for v in cf.values())} of {len(cf)} proven "
                 f"({', '.join(n for n, v in cf.items() if not v) or 'none'} failed).")
    tb = summary.get("tb")
    if tb:
        edits = ", ".join(tb.get("changed_files") or []) or "none"
        L.append(f"- Project testbench with the converted module: {tb.get('status')} "
                 f"(agent rounds {tb.get('rounds_used', 0)}, testbench or build files changed: {edits}).")
    L += ["", "## What this result does not cover", ""]
    limits = []
    if summary.get("proved_by") == "abc_only":
        limits.append("**Proved by ABC only.** EQY did not finish, so the pass rests on ABC dprove. ABC starts "
                      "every flop without an initial value at zero on both sides, so a conversion that changes "
                      "or adds an initial value can be missed. ABC read the design with SYNTHESIS defined.")
    for s in summary.get("trust_skipped", []):
        limits.append(f"Not run: {s}.")
    for n in preprocessor_notes(original_text, recipe, summary.get("defines", ())):
        limits.append(n)
    if tb and tb.get("status") in ("tb_pass", "tb_pass_after_update"):
        limits.append("The testbench pass covers only what the project's testbench exercises."
                      + (" The testbench also passes with the module's outputs inverted, so this pass "
                         "says nothing about the module." if tb.get("testbench_sees_module") is False else ""))
    if tb and tb.get("status") == "tb_baseline_fail":
        limits.append("The project's testbench does not pass on the original design, so it was not "
                      "used to check the conversion.")
    if not tb or tb.get("status") in (None, "tb_not_run"):
        limits.append("The project's own testbench was not run with the converted module (no testbench "
                      "command was given), so nothing outside the formal proof was exercised.")
    if recipe == "main":
        limits.append("Recipe `main` cannot prove a design with a memory (EQY stops with an error), and it "
                      "maps every flop to one clock, so a wrong clock is caught only by the clock check.")
    for w in summary.get("not_pass_because", []):
        limits.append(f"Open problem: {w}.")
    L += [f"- {x}" for x in limits] or ["- Nothing known."]
    return "\n".join(L) + "\n"


def write(run_dir, summary, top=""):
    path = os.path.join(run_dir, "original.sv")
    text = open(path, errors="replace").read() if os.path.exists(path) else ""
    out = os.path.join(run_dir, "report.md")
    with open(out, "w") as f:
        f.write(build(summary, text, top))
    return out
