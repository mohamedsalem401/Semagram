import tempfile
import unittest
from pathlib import Path

from semagram import agents, conjectures

FILE = """import FormalConjectures.Util.ProblemImports

/-! # Erdős Problem 1 -/

namespace Erdos1

/-- A docstring mentioning @[category research open] is not an attribute of anything. -/
@[category research open, AMS 5 11]
theorem erdos_1 : True := by
  sorry

@[category research solved, AMS 11, formal_proof using lean4 at
  "https://example.org/proof"]
theorem erdos_1.variants.weak : True := by
  sorry

section Helpers

@[category API, AMS 11]
lemma helper : True := trivial

end Helpers

@[category test]
theorem _root_.Erdos1Test : True := trivial

end Erdos1

@[category textbook, AMS 26]
theorem outside : True := by
  sorry
"""


class ReadTests(unittest.TestCase):
    def test_names_categories_subjects_and_proofs(self):
        got = {s["name"]: s for s in conjectures.read_file(FILE, "ErdosProblems")}
        self.assertEqual(
            sorted(got),
            ["Erdos1.erdos_1", "Erdos1.erdos_1.variants.weak", "Erdos1.helper", "Erdos1Test", "outside"],
        )
        self.assertEqual(got["Erdos1.erdos_1"]["category"], "research open")
        self.assertEqual(got["Erdos1.erdos_1"]["ams"], [5, 11])
        self.assertEqual(got["Erdos1.erdos_1.variants.weak"]["formal_proof"], "lean4")
        self.assertEqual(got["Erdos1.helper"]["category"], "API")
        self.assertEqual(got["Erdos1Test"]["ams"], [])
        self.assertEqual(got["outside"]["category"], "textbook")

    def test_subjects_sources_and_what_lefttosolve_settled(self):
        statements = conjectures.read_file(FILE, "ErdosProblems")
        r = conjectures.build(
            statements, {"Erdos1.erdos_1": "disproved", "Erdos1.erdos_1.variants.weak": "proved"}
        )
        self.assertEqual(r["categories"]["research open"], 1)
        number = next(s for s in r["subjects"] if s["key"] == "Number theory (11)")
        self.assertEqual((number["open"], number["solved"], number["solved_share"]), (1, 1, 50.0))
        self.assertEqual(number["open_settled_there"], 1)
        self.assertEqual(r["solved_with_formal_proof"], 1)
        self.assertEqual(
            r["open_but_settled_there"],
            [
                {
                    "name": "Erdos1.erdos_1",
                    "subjects": ["Combinatorics (05)", "Number theory (11)"],
                    "there": "disproved",
                }
            ],
        )
        text = conjectures.markdown(r, "a test")
        self.assertIn("Tagged open, settled on lefttosolve", text)
        self.assertIn("1 solved problems proved again, 0 proofs and 1 disproofs", text)


class SettledTests(unittest.TestCase):
    def test_whole_proofs_of_one_source_by_name(self):
        with tempfile.TemporaryDirectory() as tmp:
            proofs = Path(tmp) / "proofs"
            proofs.mkdir()
            files = {
                "Erdos1.erdos_1": "theorem OMA.disproof : False := by\n  simp\n",
                "Erdos1.erdos_1.variants.weak": "theorem OMA.solution : True := trivial\n",
                "Erdos2.erdos_2.R1.H1": "theorem OMA.solution : True := trivial\n",
                "oeis-a000001": "theorem OMA.solution : True := trivial\n",
            }
            for name, text in files.items():
                (proofs / f"{name}.lean").write_text(text, encoding="utf-8")
            got = agents.settled_in(Path(tmp), "formal-conjectures")
            self.assertEqual(got, {"Erdos1.erdos_1": "disproved", "Erdos1.erdos_1.variants.weak": "proved"})
            self.assertEqual(agents.settled_oeis_in(Path(tmp)), {"A000001": "proved"})


if __name__ == "__main__":
    unittest.main()
