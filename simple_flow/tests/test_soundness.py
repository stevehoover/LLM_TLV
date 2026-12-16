#!/usr/bin/env python3
"""Clock-source and directive checks (lib/soundness.py). Needs yosys.

Run: python3 simple_flow/tests/test_soundness.py
"""

import os
import shutil
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from lib import soundness  # noqa: E402

GOLD = """module m(input wire i_clk, input wire i_en, input wire i_d, output reg o_q);
always @(posedge i_clk) if (i_en) o_q <= i_d;
endmodule
"""
# SandPiper style gate: flops clocked by a hand-written `clk` alias.
GATE = """module m(input wire i_clk, input wire i_en, input wire i_d, output wire o_q);
wire clk = @CLK@;
logic q_a0, q_n1;
always_ff @(posedge clk) q_a0 <= q_n1;
assign q_n1 = i_en ? i_d : q_a0;
assign o_q = q_a0;
endmodule
"""


def write(d, name, text):
    p = os.path.join(d, name)
    with open(p, "w") as f:
        f.write(text)
    return p


def test_clock_check():
    if not shutil.which("yosys"):
        print("  (skipped: no yosys)")
        return
    d = tempfile.mkdtemp()
    gold = write(d, "gold.sv", GOLD)
    good = write(d, "good.sv", GATE.replace("@CLK@", "i_clk"))
    wrong = write(d, "wrong.sv", GATE.replace("@CLK@", "i_en"))     # a data input as clock
    r = soundness.clock_check(gold, good, "m")
    assert r["pass"], r
    r = soundness.clock_check(gold, wrong, "m")
    assert not r["pass"] and r["gate_only"] == [("i_en", "1")], r
    negedge = write(d, "neg.sv", GATE.replace("@CLK@", "i_clk").replace("posedge clk", "negedge clk"))
    assert not soundness.clock_check(gold, negedge, "m")["pass"]
    # Flops on one side only.
    comb = write(d, "comb.sv", "module m(input wire i_clk, input wire i_en, input wire i_d, output wire o_q);\n"
                                "assign o_q = i_d;\nendmodule\n")
    assert not soundness.clock_check(gold, comb, "m")["pass"]
    # Unreadable gate fails.
    bad = write(d, "bad.sv", "module m(; endmodule\n")
    assert not soundness.clock_check(gold, bad, "m")["pass"]


GEN = """module m(input wire a, output wire q);
// ---------- Generated Code Inlined Here (before 1st \\TLV) ----------
`ifndef SANDPIPER_VH
`define SANDPIPER_VH
`ifdef SYNTHESIS
   `define SP__NO_XINJ
`endif
`endif
//
// Signals declared top-level.
//
logic x_a0;
// ---------- Generated Code Ends ----------
@BODY@
endmodule
"""


def test_directive_check():
    tlv = "\\m5_TLV_version 1d: tl-x.org\n\\TLV\n   |default\n      @0\n         $x = *a; // `ifdef in a comment is fine\n"
    assert soundness.directive_check(tlv, GEN.replace("@BODY@", "assign q = x_a0;"))["pass"]
    r = soundness.directive_check(tlv, GEN.replace("@BODY@", "`ifdef FORMAL\nassign q = x_a0;\n`else\nassign q = 0;\n`endif"))
    assert not r["pass"] and r["directives"][0].endswith("`ifdef"), r
    for d in ("ifndef X", "define Y 1", "include \"z.vh\""):
        r = soundness.directive_check(tlv, GEN.replace("@BODY@", "`" + d))
        assert not r["pass"], (d, r)
    r = soundness.directive_check("\\SV\n`ifdef FORMAL\n\\TLV\n", GEN.replace("@BODY@", ""))
    assert not r["pass"] and r["directives"][0].startswith("converted.tlv:2"), r
    r = soundness.directive_check(tlv, GEN.replace("@BODY@", "/* `define X */"))
    assert r["pass"], r


if __name__ == "__main__":
    for name, fn in list(globals().items()):
        if name.startswith("test_"):
            fn()
            print("ok", name)
