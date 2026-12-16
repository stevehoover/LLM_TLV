#!/usr/bin/env python3
"""Checks of the compile-fix feedback, TL-Verilog extraction, the mutation
generator and the debug agent's file guard. Needs yosys on PATH for the
lint test; no LLM calls (the agent call is replaced by a stub).

Run: python3 simple_flow/tests/test_flow_parts.py
"""

import os
import re
import shutil
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from lib import debug_agent, llm, mutate, quality, sandpiper, trust  # noqa: E402


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as f:
        f.write(text)
    return path


# A serv_bufreg compile failure, reduced: the TLV says
# 2*W, SandPiper emits 2W, Yosys reports a syntax error on the .sv line.
TLV = """\\m5_TLV_version 1d: tl-x.org
\\m5
   use(m5-1.0)
\\SV
module m #(parameter W = 1, parameter B = W-1) (input wire clk, output wire o);
\\TLV
   |default
      @0
         \\SV_plus
            wire [2*W+B-2:0] muxdata = {data[W+B-1:0], data_tail};
         *o = 1'b0;
\\SV
endmodule
"""
GEN = """module m #(parameter W = 1, parameter B = W-1) (input wire clk, output wire o);
// ---------- Generated Code Ends ----------
               wire [2W+B-2:0] muxdata = {data[W+B-1:0], data_tail};
         assign o = 1'b0;
endmodule
"""
LOG = """[exit 0]
--- yosys elaboration of the generated Verilog ---
[yosys exit 1]

/x/run/attempt_3.sv:3: ERROR: syntax error, unexpected TOK_ID
"""


def test_locate_maps_back_to_tlv():
    d = tempfile.mkdtemp()
    tlv = write(os.path.join(d, "attempt_3.tlv"), TLV)
    gen = write(os.path.join(d, "attempt_3.sv"), GEN)
    text = sandpiper.locate_errors(LOG, gen, tlv)
    assert "generated Verilog line 3" in text, text
    assert "wire [2W+B-2:0]" in text, text
    assert "line 10 of your file: wire [2*W+B-2:0]" in text, text
    assert "`2*W`" in text and "`2W`" in text and "2 * W" in text, text


def test_fix_prompt_has_located_section():
    here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    text = open(os.path.join(here, "prompts", "fix.md")).read()
    assert "{LOCATED}" in text and "{LOG}" in text


def test_lint_implicit_clk():
    if not shutil.which("yosys"):
        print("  (skipped: no yosys)")
        return
    d = tempfile.mkdtemp()
    orig = write(os.path.join(d, "orig.sv"),
                 "module m(input wire i_clk, input wire a, output reg q);\n"
                 "always @(posedge i_clk) q <= a;\nendmodule\n")
    bad = write(os.path.join(d, "gen.sv"),
                "module m(input wire i_clk, input wire a, output wire q);\nlogic r;\n"
                "always_ff @(posedge clk) r <= a;\nassign q = r;\nendmodule\n")
    good = write(os.path.join(d, "gen2.sv"),
                 "module m(input wire i_clk, input wire a, output wire q);\nwire clk = i_clk;\n"
                 "logic r;\nalways_ff @(posedge clk) r <= a;\nassign q = r;\nendmodule\n")
    ok, log = sandpiper.elaborate(bad, "m", d, reference_sv=orig)
    assert not ok and "identifier `clk` is used but never declared" in log, log
    ok, log = sandpiper.elaborate(good, "m", d, reference_sv=orig)
    assert ok, log


def test_extract_tlv_formats():
    fenced = "Here:\n```tlv\n\\m5_TLV_version 1d: tl-x.org\nX\n```\n"
    assert llm.extract_tlv(fenced) == "\\m5_TLV_version 1d: tl-x.org\nX\n"
    blocks = ("===FILE: serv_x.tlv===\n\\m5_TLV_version 1d: tl-x.org\nY\n===END===\n"
              "===FILE: config.json===\n{}\n===END===\n===JUSTIFICATION===\nnone\n===END===\n")
    assert llm.extract_tlv(blocks) == "\\m5_TLV_version 1d: tl-x.org\nY\n"


MUT_SRC = """module m(input wire clk, input wire [3:0] a, input wire s, output wire [3:0] q);
logic [3:0] r_n1, r_a0;
always_ff @(posedge clk) r_a0[3:0] <= r_n1[3:0];
// ---------- Generated Code Ends ----------
         assign r_n1[3:0] = s ? (a & 4'b0011) : r_a0 + 4'd1;
         assign q = r_a0;
endmodule
"""


def test_mutation_candidates():
    c = mutate.candidates(MUT_SRC, "const")
    assert {mutate.apply(MUT_SRC, x)[1]["after"] for x in c} == {
        "assign r_n1[3:0] = s ? (a & 4'b0010) : r_a0 + 4'd1;",
        "assign r_n1[3:0] = s ? (a & 4'b0011) : r_a0 + 4'd0;"}, c
    ops = {mutate.apply(MUT_SRC, x)[1]["after"] for x in mutate.candidates(MUT_SRC, "op")}
    assert ops == {"assign r_n1[3:0] = s ? (a | 4'b0011) : r_a0 + 4'd1;",
                   "assign r_n1[3:0] = s ? (a & 4'b0011) : r_a0 - 4'd1;"}, ops
    conds = {mutate.apply(MUT_SRC, x)[1]["after"] for x in mutate.candidates(MUT_SRC, "cond")}
    assert conds == {"assign r_n1[3:0] = !(s) ? (a & 4'b0011) : r_a0 + 4'd1;"}, conds
    # Nothing before the "Generated Code Ends" marker or inside [..] is touched.
    for kind in ("const", "op", "cond"):
        for c in mutate.candidates(MUT_SRC, kind):
            assert mutate.apply(MUT_SRC, c)[1]["line"] == 5, (kind, c)


# From serv_compdec: every statement spans several lines; a line-based
# mutator finds no site there.
MULTI = """module m(input wire [31:0] i, input wire clk, output wire [31:0] o);
// ---------- Generated Code Ends ----------
         assign c0[31:0] =
            (i[15:14] == 2'b00) ?
               // c.addi4spn: a comment with 2'b11 and a & b ? c
               {2'b0, i[10:7], 7'h13} :
               i;
         always @(posedge clk) begin
            if (i[0] &&
                i[1])
               r <= c0 |
                    i;
         end
         assign o = r;
endmodule
"""


def test_mutation_multiline():
    k = {kind: [mutate.apply(MULTI, c)[1] for c in mutate.candidates(MULTI, kind)]
         for kind in ("const", "op", "cond")}
    assert sorted(x["after"] for x in k["const"]) == [
        "(i[15:14] == 2'b01) ?", "{2'b0, i[10:7], 7'h12} :", "{2'b1, i[10:7], 7'h13} :"], k["const"]
    assert sorted(x["after"] for x in k["op"]) == [
        "(i[15:14] != 2'b00) ?", "r <= c0 &"], k["op"]
    assert sorted(x["after"] for x in k["cond"]) == [
        "!((i[15:14] == 2'b00)) ?", "if (!(i[0] &&"], k["cond"]
    # The comment line (5) and the [..] ranges are never touched.
    for kind, xs in k.items():
        for x in xs:
            assert x["line"] != 5, (kind, x)
            assert re.findall(r"\[[^\]]*\]", x["before"]) == re.findall(r"\[[^\]]*\]", x["after"]), x


def test_make_mutants_skips_unelaboratable():
    d = tempfile.mkdtemp()
    src = write(os.path.join(d, "g.sv"), MUT_SRC)
    res = mutate.make_mutants(src, os.path.join(d, "mut"), lambda p: True)
    assert [r["kind"] for r in res] == ["const", "op", "cond"] and all("path" in r for r in res)
    res = mutate.make_mutants(src, os.path.join(d, "mut2"), lambda p: False)
    assert all("error" in r for r in res), res


GEN_BRANCH = """module m #(parameter W = 1) (input wire clk, input wire a, input wire b, output wire q);
// ---------- Generated Code Ends ----------
   generate
      if (W == 1) begin : g1
         assign q = a & b;
      end else begin : g4
         assign q = a | b;
      end
   endgenerate
endmodule
"""


GEN_SHARED = """module m #(parameter W = 1) (input wire clk, input wire a, input wire b, input wire c, output wire q);
// ---------- Generated Code Ends ----------
   wire y = c ^ (a & b);
   wire n = c | (a & b);
   assign q = (W == 1) ? y : n;
endmodule
"""


GEN_TERN = """module m #(parameter W = 1) (input wire clk, input wire a, input wire b, output wire q);
// ---------- Generated Code Ends ----------
   wire q1 = a & b;
   wire q4 = a | b;
   assign q = (W == 1) ? q1 : q4;
endmodule
"""


def test_mutant_liveness():
    # A mutant inside the inactive generate branch, or behind a constant
    # parameter ternary, cannot change behavior; the site picker must see
    # that. serv_rf_if showed a dead arm that shares subexpressions with a
    # live one, so structural netlist comparison is not enough.
    if not shutil.which("yosys"):
        print("  (skipped: no yosys)")
        return
    d = tempfile.mkdtemp()
    g = write(os.path.join(d, "g.sv"), GEN_BRANCH)
    live = write(os.path.join(d, "live.sv"), GEN_BRANCH.replace("a & b", "a | b"))
    dead = write(os.path.join(d, "dead.sv"), GEN_BRANCH.replace("q = a | b", "q = a & b"))
    assert not trust.equivalent(g, live, "m")
    assert trust.equivalent(g, dead, "m")
    assert not trust.equivalent(g, dead, "m", params=[("W", "4")])
    tern = write(os.path.join(d, "t.sv"), GEN_TERN)
    dead_t = write(os.path.join(d, "dt.sv"), GEN_TERN.replace("wire q4 = a | b", "wire q4 = !(a) | b"))
    live_t = write(os.path.join(d, "lt.sv"), GEN_TERN.replace("wire q1 = a & b", "wire q1 = !(a) & b"))
    assert trust.equivalent(tern, dead_t, "m")
    assert not trust.equivalent(tern, live_t, "m")
    shared = write(os.path.join(d, "s.sv"), GEN_SHARED)
    dead_s = write(os.path.join(d, "ds.sv"), GEN_SHARED.replace("wire n = c | (a & b);", "wire n = c & (a & b);"))
    assert trust.equivalent(shared, dead_s, "m")


def test_stuck_at_fallback():
    # No sized literal in live logic (serv_alu at W=1): the const kind
    # falls back to a stuck-at-0 right-hand side.
    d = tempfile.mkdtemp()
    src = write(os.path.join(d, "g.sv"), "module m(input wire a, input wire b, output wire q);\n"
                "// ---------- Generated Code Ends ----------\n   assign q = a & b;\nendmodule\n")
    res = mutate.make_mutants(src, os.path.join(d, "mut"), lambda p: True, kinds=("const",))
    assert res[0].get("fallback") == "stuck-at-0" and res[0]["after"] == "assign q = '0;", res


def test_quality_passthrough():
    real = ("\\m5_TLV_version 1d: tl-x.org\n\\SV\nmodule m(input wire a, output wire q);\n\\TLV\n"
            "   |default\n      @0\n         $a = *a;\n         $x = $a ^ 1'b1;\n"
            "         <<1$r = $x;\n         *q = $r;\n\\SV\nendmodule\n")
    orig = ("module m(input wire a, output wire q);\n  wire x = a ^ 1'b1;\n  reg r;\n"
            "  always @(posedge clk) r <= x;\n  assign q = r;\nendmodule\n")
    q = quality.measure(real, orig)
    assert (q["tlv_logic_assigns"], q["tlv_in_conn"], q["sv_logic_stmts"]) == (2, 1, 0), q
    assert q["tlv_share"] == 1.0 and q["verbatim_share"] == 0.0 and not q["passthrough"], q
    fake = ("\\m5_TLV_version 1d: tl-x.org\n\\SV\nmodule m(input wire a, output wire q);\n\\TLV\n"
            "   |default\n      @0\n         $a = *a;\n         \\SV_plus\n"
            "            assign x = a ^ 1'b1;\n            always @(posedge clk) r <= x;\n"
            "            assign q = r;\n\\SV\nendmodule\n")
    q = quality.measure(fake, orig)
    assert q["tlv_logic_assigns"] == 0 and q["sv_logic_stmts"] == 3 and q["assigns"] == 2, q
    assert q["passthrough"] and q["gate"] == "REJECT", q
    assert any(h.startswith("tlv_share=0") for h in q["hard_fails"]), q


def _req(d):
    orig = write(os.path.join(d, "original.sv"), "module m; endmodule\n")
    tlv = write(os.path.join(d, "converted.tlv"), "old\n")
    gen = write(os.path.join(d, "generated.sv"), "module m; endmodule\n")
    eqy = write(os.path.join(d, "check.eqy"), "[gold]\n")
    return debug_agent.DebugRequest(top="m", original_sv=orig, generated_sv=gen,
                                    converted_tlv=tlv, eqy_file=eqy, eqy_workdir="",
                                    verdict={"failing_partitions": []}, match_lines=[])


def _transcript(events):
    import json
    return "".join(json.dumps(e) + "\n" for e in events)


def _tool(uid, name, inp, is_error):
    return [{"type": "assistant", "message": {"content": [
                {"type": "tool_use", "id": uid, "name": name, "input": inp}]}},
            {"type": "user", "message": {"content": [
                {"type": "tool_result", "tool_use_id": uid, "is_error": is_error, "content": "x"}]}}]


def _with_agent(action, events=None):
    """Replace llm.call with a stub that acts on the sandbox (its cwd) and
    writes a stream-json transcript."""
    real = llm.call

    def fake(prompt, **kw):
        action(kw["cwd"])
        if kw.get("transcript") and events is not None:
            write(kw["transcript"], _transcript(events(kw["cwd"])))
        return "root cause: x", {}
    llm.call = fake
    return real


def test_debug_agent_guard():
    for name, action, want, in_changed in [
        ("edit_tlv", lambda c: write(os.path.join(c, "converted.tlv"), "new\n"), "tlv", None),
        ("no_change", lambda c: None, "none", None),
        ("edit_other", lambda c: (write(os.path.join(c, "converted.tlv"), "new\n"),
                                  write(os.path.join(c, "original.sv"), "hacked\n")),
         "none", "original.sv"),
        ("new_file", lambda c: write(os.path.join(c, "notes.txt"), "x\n"), "none", "notes.txt"),
        ("delete", lambda c: os.remove(os.path.join(c, "check.eqy")), "none", "check.eqy"),
    ]:
        d = tempfile.mkdtemp()
        req = _req(d)
        real = _with_agent(action, lambda c: _tool("t1", "Read", {"file_path": c + "/original.sv"}, False))
        try:
            res = debug_agent.run(req, d, prompt_text="p", system="s", model="m", round_no=1)
        finally:
            llm.call = real
        assert res.action == want, (name, res)
        if in_changed:
            assert in_changed in res.changed_files and "discarded" in res.notes, (name, res)
        if want == "tlv":
            assert open(res.tlv_path).read() == "new\n"
        # The run dir's own converted.tlv is never touched by the agent.
        assert open(os.path.join(d, "converted.tlv")).read() == "old\n", name


def test_debug_agent_read_confinement():
    edit = lambda c: write(os.path.join(c, "converted.tlv"), "new\n")
    outside = "/Users/x/serv/tlv/serv_m/feved.tlv"
    cases = [
        # (name, transcript events, expected action)
        ("inside_only", lambda c: _tool("a", "Read", {"file_path": "original.sv"}, False)
            + _tool("b", "Grep", {"pattern": "x", "path": "."}, False), "tlv"),
        ("outside_denied", lambda c: _tool("a", "Read", {"file_path": outside}, True), "tlv"),
        ("outside_read", lambda c: _tool("a", "Read", {"file_path": outside}, False), "none"),
        ("parent_read", lambda c: _tool("a", "Read", {"file_path": "../summary.json"}, False), "none"),
        ("outside_glob", lambda c: _tool("a", "Glob", {"pattern": "*.tlv", "path": "/Users/x"}, False), "none"),
        ("dotdot_glob", lambda c: _tool("a", "Glob", {"pattern": "../*"}, False), "none"),
        ("no_transcript", None, "none"),
    ]
    for name, events, want in cases:
        d = tempfile.mkdtemp()
        req = _req(d)
        real = _with_agent(edit, events)
        try:
            res = debug_agent.run(req, d, prompt_text="p", system="s", model="m", round_no=1)
        finally:
            llm.call = real
        assert res.action == want, (name, res)
        if want == "none":
            assert "discarded" in res.notes, (name, res)


if __name__ == "__main__":
    for name, fn in list(globals().items()):
        if name.startswith("test_"):
            fn()
            print("ok", name)
