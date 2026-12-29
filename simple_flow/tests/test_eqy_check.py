#!/usr/bin/env python3
"""Dependency-free checks of the two safety rules in lib/eqy_check.py.

Run: python3 simple_flow/tests/test_eqy_check.py
"""

import os
import shutil
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from lib import eqy_check  # noqa: E402


def touch(path, text=""):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as f:
        f.write(text)


def fake_workdir(status=("PASS",), partitions=("top.a",), part_status="PASS", matched=""):
    d = tempfile.mkdtemp()
    for s in status:
        touch(os.path.join(d, s), "summary\n")
    touch(os.path.join(d, "partition.list"),
          "".join(f"top {p} : x[0]\n" for p in partitions))
    for p in partitions:
        touch(os.path.join(d, "strategies", p, "sby_seq", "status"), part_status + "\n")
    touch(os.path.join(d, "matched.ids"), matched)
    return d


def test_filter():
    reply = "\n".join([
        "gold-match lower_hw DEFAULT_lower_hw_a0",
        "gate-match DEFAULT_x_a0 x",
        "gold-nomatch tmp_*",
        "gate-nomatch DEFAULT_y_n1",
        "[script]",
        "prep -top evil",
        "[strategy sby_seq]",
        "# a comment",
        "gold-match a b c",
        "gold-match a; rm -rf /",
        "nomatch foo",
    ])
    ok, bad = eqy_check.filter_match_lines(reply)
    assert ok == ["gold-match lower_hw DEFAULT_lower_hw_a0", "gate-match DEFAULT_x_a0 x",
                  "gold-nomatch tmp_*", "gate-nomatch DEFAULT_y_n1"], ok
    assert len(bad) == 7, bad


def test_write_refuses_unchecked():
    d = tempfile.mkdtemp()
    try:
        eqy_check.write_eqy(os.path.join(d, "x.eqy"), "g.sv", "t.sv", "top", ["[script]"])
    except ValueError:
        return
    raise AssertionError("unchecked line was written")


def test_template_sections_fixed():
    d = tempfile.mkdtemp()
    p = os.path.join(d, "x.eqy")
    eqy_check.write_eqy(p, "g.sv", "t.sv", "top", ["gold-match a b"])
    text = open(p).read()
    sections = [l for l in text.splitlines() if l.startswith("[")]
    assert sections == ["[gold]", "[gate]", "[script]", "[match top]", "[collect *]",
                        "[partition *]", "[strategy sby_seq]"], sections
    assert "@" not in text, text  # every placeholder filled
    # Recipe "main" = the [script] of origin/main fev/fev.eqy, uncommented lines.
    script = text.split("[script]\n", 1)[1].split("\n\n", 1)[0].splitlines()
    assert script == ["hierarchy -top top -check", "flatten", "proc", "clean"], script
    eqy_check.write_eqy(p, "g.sv", "t.sv", "top", ["gold-match a b"], recipe="prep")
    text = open(p).read()
    script = text.split("[script]\n", 1)[1].split("\n\n", 1)[0].splitlines()
    assert script == ["prep -top top -flatten", "setundef -anyseq"], script
    # Recipe "strict" = main read without -formal, plus memory -nordff and clk2fflogic.
    eqy_check.write_eqy(p, "g.sv", "t.sv", "top", ["gold-match a b"], recipe="strict")
    text = open(p).read()
    assert "@" not in text and "-formal" not in text.split("[gold]", 1)[1], text
    script = text.split("[script]\n", 1)[1].split("\n\n", 1)[0].splitlines()
    assert script == ["hierarchy -top top -check", "flatten", "proc", "memory -nordff", "clean",
                      "clk2fflogic"], script


def test_verdicts():
    m = "# [top] gold-match a b\ntop a b\n"
    assert eqy_check.read_verdict(fake_workdir(matched=m), 0, ["gold-match a b"])["pass"]
    # Nonzero exit code fails even if a PASS file exists.
    assert not eqy_check.read_verdict(fake_workdir(), 2)["pass"]
    # FAIL status file fails even with exit code 0.
    assert not eqy_check.read_verdict(fake_workdir(status=("FAIL",)), 0)["pass"]
    # Zero partitions is vacuous.
    v = eqy_check.read_verdict(fake_workdir(partitions=()), 0)
    assert not v["pass"] and any("vacuous" in r for r in v["reasons"]), v
    # A partition whose strategy did not PASS fails.
    assert not eqy_check.read_verdict(fake_workdir(part_status="UNKNOWN"), 0)["pass"]
    # Every match line unresolved fails; EQY's implicit 'gold-match *' is ignored.
    m2 = "# [top] gold-match a b\n# [*] gold-match *\ntop clk clk\n"
    v = eqy_check.read_verdict(fake_workdir(matched=m2), 0, ["gold-match a b"])
    assert not v["pass"] and v["match_lines_unresolved"] == ["gold-match a b"], v


def test_drop_port_lines():
    gold = {"clk", "i_a", "o_iscomp", "o_dat"}
    gate = {"clk", "i_a", "o_iscomp", "o_dat"}
    lines = ["gold-match o_iscomp DEFAULT_iscomp_a0",   # gold side is a port
             "gold-match comp_instr DEFAULT_comp_instr_a0",
             "gate-match o_iscomp iscomp_r",            # gate side is a port
             "gold-match o_dat[3] DEFAULT_dat_a0[3]",    # bit select of a port
             "gold-nomatch o_*",                         # wildcard hits ports
             "gate-nomatch DEFAULT_tmp_n1",
             "gold-match \\o_iscomp x"]                  # escaped port name
    kept, dropped = eqy_check.drop_port_lines(lines, gold, gate)
    assert kept == ["gold-match comp_instr DEFAULT_comp_instr_a0",
                    "gate-nomatch DEFAULT_tmp_n1"], kept
    assert [l for l, _ in dropped] == [lines[0], lines[2], lines[3], lines[4], lines[6]], dropped
    assert "gold name o_iscomp is a top-level port" in dropped[0][1]


def test_drop_same_name_conflicts():
    # From serv_bufreg: the gate keeps a Verilog wire c_r in \SV_plus, so
    # EQY pairs gold c_r with gate c_r by name; the LLM line conflicts.
    lines = ["gold-match c_r DEFAULT_c_r0_a0", "gold-match data data",
             "gold-match cnt DEFAULT_cnt_a0", "gate-match DEFAULT_x_a0 lsb",
             "gold-match lsb DEFAULT_lsb_a0"]
    gold_nets = {"c_r", "data", "cnt", "lsb"}
    gate_nets = {"c_r", "data", "DEFAULT_c_r0_a0", "DEFAULT_cnt_a0", "DEFAULT_x_a0",
                 "DEFAULT_lsb_a0", "lsb"}
    kept, dropped = eqy_check.drop_port_lines(lines, set(), set(), gold_nets, gate_nets)
    assert kept == ["gold-match data data", "gold-match cnt DEFAULT_cnt_a0"], kept
    assert [l for l, _ in dropped] == [lines[0], lines[3], lines[4]], dropped
    # Without net lists only ports are checked (old behavior).
    kept, _ = eqy_check.drop_port_lines(lines, set(), set())
    assert kept == lines
    # Stale lines (a name that exists on neither the nets nor the ports of
    # its side) are dropped too; wildcards and escaped names are kept.
    stale = ["gold-match data_hi data_hi", "gold-match cnt nope_a0", "gate-nomatch gone",
             "gold-match cnt", "gold-match data", "gold-match gen_*.x DEFAULT_*", "gold-nomatch data"]
    kept, dropped = eqy_check.drop_port_lines(stale, set(), set(), {"data", "cnt"}, {"data"})
    assert kept == ["gold-match data", "gold-match gen_*.x DEFAULT_*", "gold-nomatch data"], kept
    assert all("stale" in why for _, why in dropped), dropped
    # A scope with an index inside a flattened name is not a bit select.
    kept, dropped = eqy_check.drop_port_lines(
        ["gold-match gen_csr.x L1_Csr[0].L1_x_a0", "gold-match d[3] L1_Csr[0].L1_x_a0[3]"], set(), set(),
        {"gen_csr.x", "d"}, {"L1_Csr[0].L1_x_a0"})
    assert len(kept) == 2 and not dropped, (kept, dropped)


def test_top_ports_and_params():
    d = tempfile.mkdtemp()
    p = os.path.join(d, "m.sv")
    touch(p, "module m #(parameter W=1) (input wire clk, input wire [W-1:0] i_a,"
             " output wire [W-1:0] o_q);\n reg [W-1:0] r; always @(posedge clk) r <= i_a;"
             " assign o_q = r;\nendmodule\n")
    assert eqy_check.top_ports(p, "m") == {"clk", "i_a", "o_q"}
    try:
        eqy_check.top_ports(p, "not_there")
    except RuntimeError:
        pass
    else:
        raise AssertionError("missing top accepted")


def test_params_in_template():
    d = tempfile.mkdtemp()
    p = os.path.join(d, "x.eqy")
    eqy_check.write_eqy(p, "g.sv", "t.sv", "top", ["gold-match a b"],
                        params=[("W", "4"), ("RESET_STRATEGY", '"NONE"')])
    text = open(p).read()
    # Recipe main: each side is read with -defer and elaborated once with the
    # parameters, chparam before the first hierarchy (Dec 17 calibration).
    for side in ("gold", "gate"):
        sec = text.split(f"[{side}]\n", 1)[1].split("\n\n", 1)[0].splitlines()
        assert sec[0].startswith("read_verilog -defer -sv -formal"), sec
        assert sec[1:4] == ["chparam -set W 4 top", 'chparam -set RESET_STRATEGY "NONE" top',
                            "hierarchy -top top"], sec
    script = text.split("[script]\n", 1)[1].split("\n\n", 1)[0].splitlines()
    assert script == ["hierarchy -top top -check", "flatten", "proc", "clean"], script
    eqy_check.write_eqy(p, "g.sv", "t.sv", "top", ["gold-match a b"], params=[("W", "4")], recipe="prep")
    assert open(p).read().split("[script]\n", 1)[1].startswith("chparam -set W 4 top\nprep -top top")
    eqy_check.write_eqy(p, "g.sv", "t.sv", "top", ["gold-match a b"])
    assert open(p).read().split("[script]\n", 1)[1].startswith("hierarchy -top top -check")
    for bad in [("W", "4; rm"), ("W;x", "4"), ("W", "a b")]:
        try:
            eqy_check.write_eqy(p, "g.sv", "t.sv", "top", [], params=[bad])
        except ValueError:
            continue
        raise AssertionError(f"bad parameter accepted: {bad}")


def test_parse_config():
    from lib import trust
    assert trust.parse_config("W_4:W=4") == ("W_4", [("W", "4")])
    assert trust.parse_config('R:RESET_STRATEGY="NONE",W=4') == ("R", [("RESET_STRATEGY", '"NONE"'), ("W", "4")])
    assert trust.parse_config("DEFAULT:") == ("DEFAULT", [])
    for bad in ("W_4", ":W=4", "X:W"):
        try:
            trust.parse_config(bad)
        except ValueError:
            continue
        raise AssertionError(bad)


def test_counterexample_flag():
    v = eqy_check.read_verdict(fake_workdir(status=(), part_status="FAIL"), 1)
    assert not v["pass"] and v["counterexample"], v
    v = eqy_check.read_verdict(fake_workdir(status=(), part_status="ERROR"), 1)
    assert not v["pass"] and not v["counterexample"], v


def test_gold_port_renames():
    d = tempfile.mkdtemp()
    p = os.path.join(d, "x.eqy")
    eqy_check.write_eqy(p, "g.sv", "t.sv", "top", [], renames=eqy_check.parse_renames(["i_clk=clk"]))
    text = open(p).read()
    gold = text.split("[gold]\n", 1)[1].split("\n\n", 1)[0].splitlines()
    gate = text.split("[gate]\n", 1)[1].split("\n\n", 1)[0].splitlines()
    assert gold[-3:] == ["cd top", "rename i_clk clk", "cd .."], gold
    assert not any("rename" in l for l in gate), gate
    for bad in (["i_clk"], ["i_clk=clk;x"], ["a=b", "a=c"], ["a=b", "c=b"], ["a=b", "b=c"], ["a=a"]):
        try:
            eqy_check.parse_renames(bad)
        except ValueError:
            continue
        raise AssertionError(f"bad rename accepted: {bad}")
    try:
        eqy_check.write_eqy(p, "g.sv", "t.sv", "top", [], recipe="prep", renames=[("a", "b")])
    except ValueError:
        pass
    else:
        raise AssertionError("rename accepted with recipe prep")
    if not shutil.which("yosys"):
        return
    # A rename of a port that does not exist, or onto a name that exists,
    # makes Yosys fail: it can never merge two signals.
    g = os.path.join(d, "g.sv")
    with open(g, "w") as f:
        f.write("module top(input wire i_clk, input wire a, output reg q);\n"
                "always @(posedge i_clk) q <= a;\nendmodule\n")
    assert eqy_check.top_ports(g, "top", renames=[("i_clk", "clk")]) == {"clk", "a", "q"}
    for bad in ([("nope", "clk")], [("i_clk", "a")]):
        try:
            eqy_check.top_ports(g, "top", renames=bad)
        except RuntimeError:
            continue
        raise AssertionError(f"yosys accepted rename {bad}")


if __name__ == "__main__":
    for name, fn in list(globals().items()):
        if name.startswith("test_"):
            fn()
            print("ok", name)
