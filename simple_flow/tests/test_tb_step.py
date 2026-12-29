#!/usr/bin/env python3
"""Tests of the testbench step. No LLM, no network, no simulator: the agent
call is a stub, and the "simulation" is a shell command that reads files.

Run: python3 -m pytest simple_flow/tests/test_tb_step.py -q
"""

import os
import shutil
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from lib import llm, tb_step  # noqa: E402

GOOD = "module m(input wire a, output wire y);\n  assign y = a;\nendmodule\n"
SV = GOOD.replace("wire", "logic")
WRONG = SV.replace("= a", "= 1'b0")
# Passes if the design assigns y = a. SystemVerilog needs the word sv2012 in the build file.
RUN = ("if grep -q logic rtl/m.v && ! grep -q sv2012 sim/run.f; then echo syntax error; exit 2; fi\n"
       "grep -q 'assign y = a;' rtl/m.v && echo RESULT ok || echo RESULT bad\n")


class TbStep(unittest.TestCase):
    def setUp(self):
        self.d = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, self.d)
        self.proj = os.path.join(self.d, "proj")
        self.put("rtl/m.v", GOOD)
        self.put("rtl/other.v", "module other; endmodule\n")
        self.put("sim/run.f", "rtl/m.v\n")
        self.put("sim/run.sh", RUN)
        self.put("bench/m_tb.v", "if (y !== 1'b1) $error(\"bad\");\n")
        self.put("bench/expected.txt", "ok\n")

    def put(self, rel, text, root=None):
        p = os.path.join(root or self.proj, rel)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, "w") as f:
            f.write(text)
        return p

    def run_step(self, generated, agent=None, command="sh sim/run.sh", regex="RESULT ok", **kw):
        """agent: function(sandbox dir) that plays the agent's edits."""
        gen = self.put("generated.sv", generated, self.d)
        self.calls = []

        def fake(prompt, *, cwd, transcript, allowed_tools, **_):
            self.calls.append((prompt, allowed_tools))
            open(transcript, "w").close()
            if agent:
                agent(cwd)
            return "done", {}
        with mock.patch.object(llm, "call", fake):
            return tb_step.Step(self.proj, "rtl/m.v", "m", gen, command, os.path.join(self.d, "run"),
                                pass_regex=regex, **kw).run("{TOP} {EDITABLE} {SWAPPED_LOG}")

    def sv2012(self, box):
        self.put("sim/run.f", "sv2012\nrtl/m.v\n", box)

    def test_pass_without_edit(self):
        r = self.run_step(GOOD)
        self.assertEqual(r["status"], "tb_pass")
        self.assertEqual(self.calls, [])
        self.assertTrue(r["output_vs_baseline"]["identical_exact"])
        self.assertTrue(r["testbench_sees_module"])

    def test_pass_after_build_file_edit(self):
        r = self.run_step(SV, self.sv2012)
        self.assertEqual((r["status"], r["rounds_used"]), ("tb_pass_after_update", 1))
        self.assertEqual(r["changed_files"], ["sim/run.f"])
        self.assertFalse(r["swapped_before_edit"]["pass"])
        self.assertTrue(r["project_untouched"])
        with open(os.path.join(self.d, "run", "tb_changes.diff")) as f:
            self.assertIn("+sv2012", f.read())

    def test_wrong_design_fails(self):
        r = self.run_step(WRONG, self.sv2012)
        self.assertEqual((r["status"], r["rounds_used"]), ("tb_fail", 2))

    def test_forbidden_files_discard_the_round(self):
        for rel in ("rtl/m.v", "rtl/other.v", "bench/expected.txt", "bench/new_tb.v"):
            r = self.run_step(WRONG, lambda box: (self.sv2012(box), self.put(rel, GOOD, box)))
            self.assertEqual(r["status"], "tb_fail", rel)
            self.assertEqual([x["outcome"] for x in r["rounds"]], ["discarded"] * 2, rel)
            self.assertEqual(r["changed_files"], [])

    def test_faked_output_is_discarded(self):
        r = self.run_step(WRONG, lambda box: self.put("sim/run.sh", RUN + "echo RESULT ok\n", box))
        self.assertEqual(r["status"], "tb_fail")
        self.assertIn("adds a print", r["rounds"][0]["reasons"][0])

    def test_canary_discards_a_blind_testbench(self):
        blind = RUN.replace("grep -q 'assign y = a;'", "grep -q 'assign y'")
        r = self.run_step(WRONG, lambda box: (self.sv2012(box), self.put("sim/run.sh", blind, box)))
        self.assertEqual(r["status"], "tb_fail")
        self.assertIn("broken design", r["rounds"][0]["reasons"][0])

    def test_baseline_fail_and_not_run(self):
        self.assertEqual(self.run_step(GOOD, regex="NEVER")["status"], "tb_baseline_fail")
        self.assertEqual(self.run_step(GOOD, command="")["status"], "tb_not_run")
        self.assertEqual(self.calls, [])

    def test_timeout_is_not_a_pass(self):
        r = self.run_step(GOOD, command="echo RESULT ok; sleep 30", timeout=1)
        self.assertEqual(r["status"], "tb_baseline_fail")
        self.assertTrue(r["baseline"]["timed_out"])

    def test_failed_call_stops_the_rounds(self):
        def fail(_box):
            raise llm.LLMError("rate limit")
        r = self.run_step(SV, fail)
        self.assertEqual((r["status"], len(self.calls)), ("tb_fail", 1))

    def test_editable_list(self):
        self.assertEqual(tb_step.editable_files(self.proj, "rtl/m.v"),
                         ["bench/m_tb.v", "sim/run.f", "sim/run.sh"])
        self.assertEqual(tb_step.editable_files(self.proj, "rtl/m.v", protect=["sim/*"]), ["bench/m_tb.v"])

    def test_edit_problems(self):
        old = "if (dut.cnt !== 8'h55) $error(\"bad\");\n"
        self.assertEqual(tb_step.edit_problems("t.v", old, old.replace("cnt", "DEFAULT_cnt_a0"), "m"), [])
        for new in (old.replace("55", "54"), old.replace("!==", "==="), "", old + "$display(x);\n",
                    old + "module m; endmodule\n"):
            self.assertTrue(tb_step.edit_problems("t.v", old, new, "m"), new)
        self.assertEqual(tb_step.edit_problems("run.sh", "iverilog a.v\n", "iverilog -g2012 a.v\n", "m"), [])
        self.assertTrue(tb_step.edit_problems("run.sh", "vvp a\n", "vvp a || true\n", "m"))

    def test_compare_output_reports_removed_lines(self):
        c = tb_step.compare_output("hi\n", "INFO: x.v:9: SandPiper configuration: simulation\nhi\n")
        self.assertFalse(c["identical_exact"])
        self.assertTrue(c["identical_after_noise_removed"])
        self.assertEqual(len(c["removed_from_final"]), 1)
        self.assertFalse(tb_step.compare_output("hi\n", "ho\n")["identical_after_noise_removed"])


if __name__ == "__main__":
    unittest.main()
