import json
import os
import tempfile
import unittest
from dataclasses import asdict
from unittest import mock

from semagram import holes

PROOF = """\
import Semagram

namespace Demo

theorem two_steps (n : Nat) (h : 0 < n) : n + n = 2 * n ∧ 1 ≤ n := by
  have double : n + n = 2 * n := by
    rw [Nat.two_mul]
  have pos (k : Nat) : 1 ≤ n := by omega
  have e := Nat.succ_le_of_lt h
  have f : n = n :=
    rfl
  constructor
  · exact double
  · -- a comment line inside the bullet
    exact pos 0

theorem later : True := by
  trivial

end Demo
"""


class FindHolesTest(unittest.TestCase):
    def setUp(self):
        self.holes = holes.find_holes(PROOF, "Demo.lean")

    def test_typed_tactic_haves_and_bullets_only(self):
        # `have e := ...` states no goal; `have f : ... :=` is a term: neither is a hole.
        self.assertEqual(
            [(h.kind, h.line) for h in self.holes], [("have", 6), ("have", 8), ("bullet", 13), ("bullet", 14)]
        )

    def test_blocks_and_sizes(self):
        double, pos, first, second = self.holes
        self.assertEqual(double.block.strip(), "rw [Nat.two_mul]")
        self.assertEqual(double.lines, 1)
        self.assertTrue(pos.trivial)
        self.assertFalse(double.trivial)
        self.assertEqual(first.block, "exact double")
        self.assertEqual(second.lines, 1)  # the comment line is not code
        self.assertTrue(second.block.endswith("exact pos 0"))

    def test_with_tactic_keeps_the_rest(self):
        double, _, _, second = self.holes
        out = holes.with_tactic(PROOF, double, "omega")
        self.assertIn("have double : n + n = 2 * n := by omega\n  have pos", out)
        self.assertNotIn("Nat.two_mul", out)
        out = holes.with_tactic(PROOF, second, "simp_all")
        self.assertIn("  · simp_all\n\ntheorem later", out)

    def test_truncated_stops_before_the_next_command(self):
        out = holes.truncated(PROOF, self.holes[0])
        self.assertTrue(out.rstrip().endswith("exact pos 0"))
        self.assertNotIn("theorem later", out)

    def test_plain_header(self):
        code = (
            "module\n\npublic import Mathlib.Order.WellFounded\nimport Mathlib.Tactic.Ring\n\n"
            "theorem t : True := trivial\n"
        )
        out = holes.plain_header(code, mathlib=True)
        self.assertFalse(out.startswith("module"))
        self.assertNotIn("public import", out)
        self.assertLess(out.index("import Aesop"), out.index("import Mathlib.Order.WellFounded"))
        self.assertEqual(holes.plain_header("import Semagram\n", mathlib=False), "import Semagram\n")


class ProgressTest(unittest.TestCase):
    def test_a_stopped_run_resumes_from_its_finished_holes(self):
        hole = holes.find_holes(PROOF, "Demo.lean")[0]
        key = holes._hole_key(PROOF, hole)
        self.assertNotEqual(key, holes._hole_key(PROOF + "\n", hole))  # an edited file is tried again
        with tempfile.TemporaryDirectory() as root, mock.patch.dict(os.environ, {"SEMAGRAM_ROOT": root}):
            self.assertEqual(holes._finished(), {})
            out = holes.Outcome(
                hole.id, hole.file, hole.line, hole.kind, hole.lines, False, closed_by="omega"
            )
            holes.progress_path().parent.mkdir(parents=True)
            holes.progress_path().write_text(json.dumps({"key": key, **asdict(out)}) + "\n", encoding="utf-8")
            self.assertEqual(holes.Outcome(**holes._finished()[key]), out)


class SummaryTest(unittest.TestCase):
    def test_counts_and_bars(self):
        def hole(trivial=False, control="ok", closed_by="", lines=1):
            return {
                "trivial": trivial,
                "control": control,
                "closed_by": closed_by,
                "lines": lines,
                "tries": {},
            }

        s = holes.summarize(
            [
                hole(trivial=True, control="trivial"),
                hole(control="error"),
                hole(closed_by="omega"),
                hole(lines=4),
                hole(lines=2),
            ]
        )
        self.assertEqual(
            (s["holes"], s["trivial"], s["control_failed"], s["counted"], s["closed"]), (5, 1, 1, 3, 1)
        )
        self.assertEqual(s["residue_median_lines"], 3)
        self.assertEqual(s["closed_by"], {"omega": 1})
        self.assertIn("automation first", holes.verdict(0.5))
        self.assertIn("cheap-model", holes.verdict(0.2))
        self.assertIn("sketches", holes.verdict(0.19))


if __name__ == "__main__":
    unittest.main()
