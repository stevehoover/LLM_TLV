#!/usr/bin/env python3
"""Dependency-free checks of the two safety rules in lib/eqy_check.py.

Run: python3 simple_flow/tests/test_eqy_check.py
"""

import os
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
                        "[strategy sby_seq]"], sections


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


if __name__ == "__main__":
    for name, fn in list(globals().items()):
        if name.startswith("test_"):
            fn()
            print("ok", name)
