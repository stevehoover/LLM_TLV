#!/usr/bin/env python3
"""Tests for rename_sigs.py. Each case runs the script in a temporary
directory on a small wip.tlv and compares the resulting file and the exit code.

Run: python3 rename_sigs_test.py   (prints "N/N cases passed", exit 1 on fail)
"""
import os
import subprocess
import sys
import tempfile

SCRIPT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "rename_sigs.py")

# (what is tested, arguments, wip.tlv before, wip.tlv after, exit code)
CASES = [
    ("plain rename", ["foo", "bar"],
     "assign foo = in; assign out = foo; assign foo_b = in;",
     "assign bar = in; assign out = bar; assign foo_b = in;", 0),
    ("Verilog signal to pipesignal", ["foo", "$foo"],
     "assign foo = in; assign out = foo;",
     "assign $foo = in; assign out = $foo;", 0),
    ("plain name also renames the pipesignal", ["foo", "bar"],
     "$foo = $in; $out = >>1$foo;",
     "$bar = $in; $out = >>1$bar;", 0),
    ("new name is taken", ["foo", "bar"],
     "assign foo = in; assign bar = foo;", None, 1),
    ("new pipesignal is taken", ["foo", "$foo"],
     "$foo = $in; assign out = foo;", None, 1),
    ("two signals, one new name", ["aa", "cc", "bb", "cc"],
     "assign aa = in; assign bb = aa;", None, 1),
    ("two signals, new names that differ only in $", ["aa", "cc", "bb", "$cc"],
     "$aa = $in; assign out = bb;", None, 1),
    ("one signal, two new names", ["aa", "bb", "aa", "cc"],
     "assign aa = in;", None, 1),
    ("same pair twice", ["aa", "bb", "aa", "bb"],
     "assign aa = in;", "assign bb = in;", 0),
    ("forced swap", ["-f", "aa", "bb", "bb", "aa"],
     "assign aa = in; assign bb = aa;",
     "assign bb = in; assign aa = bb;", 1),
    ("forced rename of a pipesignal", ["-f", "$foo", "$bar"],
     "$foo = $in; $out = >>1$foo;",
     "$bar = $in; $out = >>1$bar;", 1),
]


def main():
    passed = 0
    for what, args, before, after, code in CASES:
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "wip.tlv")
            with open(path, "w") as f:
                f.write(before)
            r = subprocess.run([sys.executable, SCRIPT, *args], cwd=d, capture_output=True, text=True)
            with open(path) as f:
                got = f.read()
        want = before if after is None else after
        if got == want and r.returncode == code:
            passed += 1
        else:
            print(f"FAIL: {what}: {' '.join(args)}\n  want ({code}): {want}\n  got  ({r.returncode}): {got}\n{r.stdout}{r.stderr}")
    print(f"{passed}/{len(CASES)} cases passed")
    sys.exit(passed != len(CASES))


if __name__ == "__main__":
    main()
