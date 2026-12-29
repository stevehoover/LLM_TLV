#!/usr/bin/env python3
"""Checks of the ABC fallback (lib/abc_check.py) and the user report (lib/report.py).

Run: python3 simple_flow/tests/test_abc_report.py   (needs yosys and yosys-abc)
"""

import os
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from lib import abc_check, report  # noqa: E402

GOLD = """module top(input clk, input rst, input [3:0] a, output reg [3:0] q);
  reg [3:0] mem [0:3];
  reg [1:0] p;
  always @(posedge clk) begin
    if (rst) p <= 0; else p <= p + 1;
    mem[p] <= a;
    q <= mem[p + 2'd1];
  end
endmodule
"""
# Same behavior, written differently.
SAME = GOLD.replace("p <= p + 1;", "p <= p + 2'd1;").replace("q <= mem[p + 2'd1];", "q <= mem[(p + 2'd1) & 2'd3];")
# Wrong read address.
WRONG = GOLD.replace("q <= mem[p + 2'd1];", "q <= mem[p];")
# Flop clocked by a data input instead of clk.
WRONG_CLK = GOLD.replace("always @(posedge clk)", "always @(posedge rst)")


def _pair(d, gate_text):
    g, t = os.path.join(d, "gold.sv"), os.path.join(d, "gate.sv")
    open(g, "w").write(GOLD)
    open(t, "w").write(gate_text)
    return g, t


def test_abc_verdicts():
    d = tempfile.mkdtemp()
    for name, text, want in (("same", SAME, "PASS"), ("wrong", WRONG, "FAIL"), ("wrong_clk", WRONG_CLK, "FAIL")):
        os.makedirs(os.path.join(d, name))
        g, t = _pair(os.path.join(d, name), text)
        r = abc_check.run_abc(g, t, "top", os.path.join(d, name, "abc_out"), timeout=120)
        assert r["verdict"] == want, (name, r)
        assert r["pass"] == (want == "PASS")
        assert r["initial_state"].startswith("zero")


def test_abc_output_parse():
    f = abc_check.read_abc_output
    assert f("Networks are equivalent.  Time = 0.01 sec", 0) == "PASS"
    assert f("Networks are NOT EQUIVALENT.", 0) == "FAIL"
    assert f("Output 0 of miter \"miter\" was asserted in frame 2.", 0) == "FAIL"
    assert f("Networks are UNDECIDED.", 0) == "UNKNOWN"
    assert f("", None) == "TIMEOUT"


def test_abc_script_is_the_measured_recipe():
    ys = abc_check.miter_script("g.sv", "t.sv", "top", params=[("W", "4")])
    assert ys.count("read_verilog -defer -sv -DSYNTHESIS") == 2 and "-formal" not in ys
    assert ys.count("chparam -set W 4 top") == 2
    assert "proc -ifx; flatten; memory -nordff; opt_clean; setundef -anyseq" in ys
    for line in ("miter -equiv -flatten gold gate miter", "setundef -zero -init", "clk2fflogic",
                 "write_aiger -zinit miter.aig"):
        assert line in ys, line


def test_report_preprocessor_notes():
    v = ("module m(input c, output reg q);\n`ifdef FORMAL\n  always @(posedge c) q <= 1;\n`else\n"
         "  always @(posedge c) q <= 0;\n`endif\n// `ifdef IGNORED_IN_COMMENT\n`ifndef SYNTHESIS\n"
         "  initial q = 0;\n`endif\n`ifdef RISCV_FORMAL\n`endif\nendmodule\n")
    assert sorted(report.directive_macros(v)) == ["FORMAL", "RISCV_FORMAL", "SYNTHESIS"]
    main = "\n".join(report.preprocessor_notes(v, "main"))
    assert "`FORMAL` was defined during the proof" in main and "`SYNTHESIS` was not defined" in main
    strict = "\n".join(report.preprocessor_notes(v, "strict"))
    assert "`FORMAL` was not defined during the proof" in strict and "`SYNTHESIS` was defined" in strict
    assert "`RISCV_FORMAL` was defined" in "\n".join(report.preprocessor_notes(v, "strict", ["RISCV_FORMAL"]))
    assert report.preprocessor_notes("module m; endmodule", "main") == []


def test_report_abc_only_and_plain_pass():
    eqy = {"step": "eqy", "pass": True, "timed_out": True, "partitions": 0, "match_lines_total": 2,
           "wall_s": 20.0, "abc": {"verdict": "PASS", "wall_s": 3.1}}
    s = {"final": "pass_abc_only", "eqy_recipe": "strict", "steps": [eqy], "proved_by": "abc_only",
         "clock_check": {"pass": True}, "trust_skipped": ["mutation check (needs EQY, which timed out)"]}
    text = report.build(s, "module m; endmodule", "m")
    assert "Result: **pass_abc_only**" in text and "**Proved by ABC only.**" in text
    assert "EQY, recipe `strict`): timed out" in text and "Not run: mutation check" in text
    assert "zero" in text and "testbench was not run" in text
    s2 = {"final": "pass", "eqy_recipe": "strict", "proved_by": "eqy", "clock_check": {"pass": True},
          "mutation": {"caught": 3, "total": 3}, "tb": {"status": "tb_pass"},
          "steps": [{"step": "eqy", "pass": True, "timed_out": False, "partitions": 5,
                     "match_lines_total": 2, "wall_s": 4.0}]}
    text = report.build(s2, "module m; endmodule", "m")
    assert "ABC" not in text and "3 of 3 planted bugs caught" in text and "tb_pass" in text
    assert "covers only what the project's testbench exercises" in text
    assert "says nothing about the module" not in text
    s2["tb"] = {"status": "tb_pass", "testbench_sees_module": False}
    assert "says nothing about the module" in report.build(s2, "module m; endmodule", "m")
    del s2["tb"]
    assert "testbench was not run" in report.build(s2, "module m; endmodule", "m")


if __name__ == "__main__":
    for name, fn in list(globals().items()):
        if name.startswith("test_"):
            fn()
            print("ok", name)
