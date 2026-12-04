import json
import tempfile
import unittest
from pathlib import Path

from semagram import prose


def thm(i, title, categories, proofs=()):
    return {"id": i, "type": "theorem", "title": title, "categories": categories, "proofs": list(proofs)}


def proof(lines, refs=(), ref_ids=()):
    return {"contents": lines, "refs": list(refs), "ref_ids": list(ref_ids)}


DATA = {
    "dataset": {
        "theorems": [
            thm(0, "Principle of Mathematical Induction", ["Proofs by Induction", "Natural Numbers"]),
            thm(
                1,
                "Sum of Odd Numbers",
                ["Square Numbers", "Odd Numbers"],
                [
                    proof(
                        [
                            "The proof proceeds by [[Principle of Mathematical Induction|induction]].",
                            "$n = 1$",
                        ],
                        ["Principle of Mathematical Induction"],
                        [0, 0, 3],
                    )
                ],
            ),
            thm(
                2,
                "Compact Subspace of Hausdorff Space is Closed",
                ["Compact Spaces", "Hausdorff Spaces"],
                [proof(["Suppose not.", "This is a contradiction."], [], [0, 3])],
            ),
            thm(
                3,
                "Union is Associative",
                ["Set Union", "Associativity"],
                [proof(["=== Case 1 ===", "In either case:"])],
            ),
            thm(4, "A Named Theorem", ["Named Theorems"]),
        ],
        "definitions": [
            {
                "id": 5,
                "type": "definition",
                "title": "Definition:Set",
                "categories": ["Definitions/Set Theory"],
            }
        ],
    }
}


class FieldTests(unittest.TestCase):
    def test_categories_vote_for_one_field(self):
        self.assertEqual(prose.field_of(["Prime Numbers", "Divisors", "Real Analysis"]), "Number theory")
        self.assertEqual(prose.field_of(["Examples of First Order ODEs"]), "Analysis")  # not order theory
        self.assertEqual(prose.field_of(["Topological Subspaces"]), "Topology")  # not logic
        self.assertEqual(prose.field_of(["Trigonometric Identities"]), "Analysis")  # not metric spaces
        self.assertEqual(prose.field_of(["Definitions/Set Theory"]), "Set theory")
        self.assertIsNone(prose.field_of(["Named Theorems"]))


class MethodTests(unittest.TestCase):
    def test_methods_from_words_and_linked_titles(self):
        self.assertEqual(prose.methods_in("We use strong induction on n."), ["strong-induction"])
        self.assertEqual(prose.methods_in("by the inductive hypothesis"), ["induction"])
        self.assertEqual(prose.methods_in("", ["Proof by Contradiction"]), ["contradiction"])
        self.assertEqual(prose.methods_in("Summing in two ways, counting pairs both ways..."), [])
        self.assertEqual(prose.methods_in("We count the pairs in two ways."), ["double-counting"])
        self.assertEqual(prose.methods_in("The sum telescopes."), ["telescoping"])

    def test_links_keep_their_text_and_formulas_go(self):
        text = prose.proof_text(["By [[Definition:Prime Number|primality]], $p \\divides n$ fails."])
        self.assertEqual(" ".join(text.split()), "By primality, fails.")


class BuildTests(unittest.TestCase):
    def test_counts_borrowing_and_most_used(self):
        r = prose.build(prose.read(DATA))
        self.assertEqual((r["theorems"], r["with_proof"], r["proofs"], r["definitions"]), (5, 3, 3, 1))
        fields = {f["field"]: f for f in r["fields"]}
        nt = fields["Number theory"]
        # links to theorems 0 (Number theory) and 3 (Set theory), each once though 0 is linked twice
        self.assertEqual((nt["uses"], nt["borrowed"]), (2, 50.0))
        self.assertEqual(nt["methods"]["induction"], 100.0)
        self.assertEqual(fields["Topology"]["methods"]["contradiction"], 100.0)
        self.assertEqual(fields["Set theory"]["methods"]["case-analysis"], 100.0)
        self.assertEqual(r["most_used"][0], ["Principle of Mathematical Induction", "Number theory", 66.7])

    def test_written_beside_mathlib(self):
        atlas = {
            "methods": {m: 0.0 for m in prose.METHODS} | {"case-analysis": 6.6, "induction": 2.2},
            "fields": {"NumberTheory": {"cites_own_field": 30.0}, "Topology": {"cites_own_field": 50.0}},
        }
        with tempfile.TemporaryDirectory() as tmp:
            folder, root = Path(tmp) / "np", Path(tmp) / "root"
            folder.mkdir()
            (root / "atlas").mkdir(parents=True)
            (folder / "naturalproofs_proofwiki.json").write_text(json.dumps(DATA), encoding="utf-8")
            (root / "atlas" / "atlas.json").write_text(json.dumps(atlas), encoding="utf-8")
            r = prose.write(folder, root)
            text = (root / "atlas" / "prose.md").read_text(encoding="utf-8")
        self.assertEqual(
            r["against"]["borrowing_mathlib"]["rows"][0], ["Number theory", "NumberTheory", 50.0, 70.0]
        )
        self.assertIn("| induction | 33.3% |  | 2.2% |", text)
        self.assertIn("CC BY-SA 4.0", text)


if __name__ == "__main__":
    unittest.main()
