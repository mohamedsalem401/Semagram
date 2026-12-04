import tempfile
import unittest
from pathlib import Path

from semagram import projects

MATHLIB = {
    "Algebra/Group.lean": """namespace Group
theorem mul_one_eq (a : G) : a * 1 = a := by simp
theorem one_mul_eq (a : G) : 1 * a = a := by rw [one_mul]
end Group
""",
    "Analysis/Bound.lean": """theorem real_bound (x : Real) : x ≤ x + 1 := by linarith
theorem real_pos (x : Real) : 0 < x ^ 2 + 1 := by positivity
""",
}

PROJECT = """open Group

theorem step (a : G) : a * 1 * 1 = a := by
  rw [mul_one_eq, mul_one_eq]

theorem main (a : G) : a * 1 * 1 = a := by
  exact step a

theorem later (x : Real) : x ≤ x + 2 := by
  sorry
"""


def make(tmp: Path, generated: bool = False) -> tuple[Path, Path]:
    ml = tmp / "mathlib4" / "Mathlib"
    for rel, text in MATHLIB.items():
        (ml / rel).parent.mkdir(parents=True, exist_ok=True)
        (ml / rel).write_text(text, encoding="utf-8")
    base = tmp / "lean-projects"
    for rel in (
        "FLT/FLT/Main.lean",
        "FLT/.lake/packages/x/X.lean",
        "FLT/FLTTest/T.lean",
        "FLT/blueprint/B.lean",
    ):
        (base / rel).parent.mkdir(parents=True, exist_ok=True)
        (base / rel).write_text(PROJECT, encoding="utf-8")
    if generated:
        (base / "FLT" / "FLT" / "Generated").mkdir()
        (base / "FLT" / "FLT" / "Generated" / "G.lean").write_text(PROJECT, encoding="utf-8")
    return base, ml


class ReadTests(unittest.TestCase):
    def test_only_the_projects_own_files(self):
        with tempfile.TemporaryDirectory() as tmp:
            base, _ = make(Path(tmp))
            files = [p.relative_to(base).as_posix() for p in projects.lean_files(base / "FLT")]
        self.assertEqual(files, ["FLT/FLT/Main.lean"])

    def test_theorems_open_and_tactics(self):
        ths = projects.read_theorems(PROJECT)
        self.assertEqual([t["name"] for t in ths], ["step", "main", "later"])
        self.assertEqual([t["open"] for t in ths], [False, False, True])
        self.assertEqual(ths[0]["tactics"], ["rw"])

    def test_citations_split_between_the_project_and_mathlib(self):
        with tempfile.TemporaryDirectory() as tmp:
            _, ml = make(Path(tmp))
            mathlib = projects.read_mathlib(ml)
        self.assertEqual(mathlib["home"]["Group.mul_one_eq"], "Algebra")
        self.assertEqual(mathlib["fields"], {"Algebra": 50.0, "Analysis": 100.0})
        p = projects.profile(projects.read_theorems(PROJECT), mathlib["home"])
        self.assertEqual(p["cites_mathlib"], 50.0)  # `mul_one_eq` from Mathlib, `step` its own
        self.assertEqual(p["mathlib_fields"], [["Algebra", 100.0]])
        self.assertEqual(p["open"], 33.3)


class BuildTests(unittest.TestCase):
    def test_generated_files_read_apart_and_h11(self):
        with tempfile.TemporaryDirectory() as tmp:
            base, ml = make(Path(tmp), generated=True)
            old = projects.MIN_THEOREMS
            projects.MIN_THEOREMS = 1
            try:
                r = projects.write(base, ml, Path(tmp) / "root")
            finally:
                projects.MIN_THEOREMS = old
            text = (Path(tmp) / "root" / "atlas" / "projects.md").read_text(encoding="utf-8")
        self.assertEqual([p["project"] for p in r["projects"]], ["FLT", "FLT (generated)"])
        flt = r["projects"][0]
        self.assertEqual((flt["field"], flt["field_automation"], flt["automation"]), ("Algebra", 50.0, 0.0))
        self.assertEqual(flt["gap"], -50.0)
        self.assertEqual(r["h11"], {"projects": 1, "off": ["FLT"], "within": 0, "verdict": "refuted"})
        self.assertIn("## What they borrow from Mathlib", text)
        self.assertIn("H11 is refuted", text)


if __name__ == "__main__":
    unittest.main()
