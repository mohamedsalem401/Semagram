import tempfile
import unittest
from pathlib import Path

from semagram import history

OLD = """theorem two_add (n : Nat) : n + 2 = 2 + n := by
  rw [Nat.add_comm]

theorem pos (x : Nat) : 0 < x + 1 := by
  exact Nat.succ_pos x
"""

NEW = """theorem two_add (n : Nat) : n + 2 = 2 + n := by
  omega

theorem pos (x : Nat) : 0 < x + 1 := by
  positivity
"""


class HistoryTests(unittest.TestCase):
    def test_verdict(self):
        self.assertEqual(history.verdict([20.0, 21.0, 22.0]), "supported")
        self.assertEqual(history.verdict([20.0, 19.6, 22.0]), "supported")  # within the half point
        self.assertEqual(history.verdict([20.0, 19.0, 22.0]), "refuted")
        self.assertEqual(history.verdict([20.0, 20.0]), "refuted")  # no rise

    def test_releases_compare(self):
        with tempfile.TemporaryDirectory() as tmp:
            base, root = Path(tmp) / "history", Path(tmp) / "root"
            for tag, text in (("v4.0.0", OLD), ("v4.36.0", NEW)):
                f = base / tag / "Mathlib" / "Data"
                f.mkdir(parents=True)
                (f / "Nat.lean").write_text(text, encoding="utf-8")
            r = history.write(base, root)
            page = (root / "atlas" / "history.md").read_text(encoding="utf-8")
        self.assertEqual([x["release"] for x in r["releases"]], ["v4.0.0", "v4.36.0"])
        self.assertEqual(r["releases"][0]["date"], "")  # no clone to date it from, never the enclosing repo
        self.assertEqual(r["h13"]["automation"], [0.0, 100.0])
        self.assertEqual(r["h13"]["verdict"], "supported")
        self.assertEqual(r["releases"][1]["watch"]["omega"], 50.0)
        self.assertIn("| `omega` | 0.0% | 50.0% |", page)
        self.assertIn("H13 is supported", page)


if __name__ == "__main__":
    unittest.main()
