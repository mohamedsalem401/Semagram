import json
import tempfile
import unittest
from pathlib import Path

from semagram import retro

MATHLIB = {
    "Algebra/Group.lean": """namespace Group
theorem mul_one_eq (a : G) : a * 1 = a := by simp
theorem one_mul_eq (a : G) : 1 * a = a := by rw [one_mul]
theorem mul_comm_eq (a b : G) : a * b = b * a := by exact mul_comm a b
end Group
""",
    "Analysis/Bound.lean": """theorem real_bound (x : Real) : x ≤ x + 1 := by linarith
theorem real_pos (x : Real) : 0 < x ^ 2 + 1 := by positivity
""",
}

# The main theorem cites `step` by name; `step` reaches `IsNice.deep` only through dot notation
# (`h.deep`), and `deep` cites a lemma by a name followed by a field (`base.symm`).
PROJECT = """open Group

theorem base (a : G) : a * 1 = a := by
  simp [mul_one_eq]

theorem IsNice.deep (h : IsNice a) : a * 1 = a := by
  exact base.symm.symm

theorem step (h : IsNice a) : a * 1 * 1 = a := by
  rw [mul_one_eq]
  exact h.deep

theorem main_thm (h : IsNice a) : a * 1 * 1 = a := by
  by_cases hx : a = a
  · exact step h
  · exact step h

theorem unused (x : Real) : x ≤ x + 2 := by
  linarith
"""


class RetroTests(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="semagram-retro-"))
        self.mathlib = self.tmp / "mathlib4" / "Mathlib"
        for rel, text in MATHLIB.items():
            (self.mathlib / rel).parent.mkdir(parents=True, exist_ok=True)
            (self.mathlib / rel).write_text(text, encoding="utf-8")
        self.base = self.tmp / "lean-projects"
        (self.base / "pfr" / "PFR").mkdir(parents=True)
        (self.base / "pfr" / "PFR" / "Main.lean").write_text(PROJECT, encoding="utf-8")
        self.old = dict(retro.MAIN)
        retro.MAIN.clear()
        retro.MAIN["pfr"] = "main_thm"

    def tearDown(self):
        retro.MAIN.clear()
        retro.MAIN.update(self.old)

    def test_the_tree_follows_names_dot_notation_and_fields(self):
        home, sets = retro.tactic_sets(self.mathlib)
        steps = retro.read_steps(self.base / "pfr", home)
        depth = retro.depths(steps, "main_thm")
        self.assertEqual(depth, {"main_thm": 0, "step": 1, "IsNice.deep": 2, "base": 3})
        self.assertNotIn("unused", depth)
        self.assertEqual(steps["main_thm"].methods, ["case-analysis"])
        self.assertEqual(steps["step"].cites, ["Algebra"])

    def test_a_fields_80_percent_set_is_counted_as_the_atlas_counts(self):
        _, sets = retro.tactic_sets(self.mathlib)
        # Algebra's three proofs use simp, rw and exact once each: 80% of three uses needs all three.
        self.assertEqual(sets["Algebra"], {"simp", "rw", "exact"})

    def test_the_pages_say_what_was_read(self):
        root = self.tmp / "repo"
        r = retro.write(self.base, self.mathlib, root)
        (t,) = r["trees"]
        self.assertEqual((t["theorem"], t["theorems"], t["depth"], t["fan_out"]), ("main_thm", 4, 3, 1))
        self.assertEqual(t["chain"], ["main_thm", "step", "IsNice.deep", "base"])
        self.assertEqual(t["carried"], 100.0)
        # A tree under MIN_TREE theorems counts for neither hypothesis.
        self.assertEqual(r["h14"]["trees"], 0)
        page = (root / "atlas" / "retro" / "pfr.md").read_text(encoding="utf-8")
        self.assertIn("`main_thm` → `step` → `IsNice.deep` → `base`", page)
        self.assertIn("[pfr](pfr.md)", (root / "atlas" / "retro" / "README.md").read_text(encoding="utf-8"))
        json.loads((root / "atlas" / "retro" / "retro.json").read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
