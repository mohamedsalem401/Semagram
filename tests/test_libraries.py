import json
import tempfile
import unittest
from pathlib import Path

from semagram import libraries

ATLAS = {
    "theorems": 100,
    "fields": {
        "NumberTheory": {"tags": {"computational": 30.0, "analytic": 5.0}},
        "Combinatorics": {"tags": {"computational": 20.0}},
        "Topology": {"tags": {"computational": 10.0}},
        "Order": {"tags": {"computational": 5.0}},
        "Data": {"tags": {"computational": 50.0}},  # no subject: left out
    },
}
AFP = {
    "theorems": 50,
    "all": {"automation": 40.0},
    "fields": [
        {"field": "Number theory", "automation": 60.0},
        {"field": "Combinatorics", "automation": 50.0},
        {"field": "Topology", "automation": 40.0},
        {"field": "Order", "automation": 30.0},
        {"field": "Security", "automation": 99.0},  # no subject
    ],
}
AGENTS = {
    "ai": {"theorems": 70},
    "sources": [{}, {}],
    "automation_share": {"ai": 33.0, "mathlib": 25.0},
    "by_subject": [{"code": 11, "automation": 10.0}, {"code": 5, "automation": 20.0}],
}


class AutomationTests(unittest.TestCase):
    def test_rankings_on_shared_subjects(self):
        a = libraries.automation_by_subject(ATLAS, AFP, AGENTS)
        self.assertEqual(a["libraries"], ["Mathlib", "AFP", "AI proofs"])
        pairs = {(p["a"], p["b"]): p for p in a["pairs"]}
        self.assertEqual(pairs[("Mathlib", "AFP")]["subjects"], 4)
        self.assertEqual(pairs[("Mathlib", "AFP")]["spearman"], 1.0)
        self.assertIsNone(pairs[("Mathlib", "AI proofs")]["spearman"])  # two shared subjects are too few
        self.assertEqual(a["rows"][0], ["Combinatorics (05)", 20.0, 50.0, 20.0])
        self.assertEqual(len(a["rows"]), 4)


class PageTests(unittest.TestCase):
    def test_reads_whatever_digests_exist(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "atlas").mkdir()
            for name, data in (("atlas", ATLAS), ("afp", AFP), ("agents", AGENTS)):
                (root / "atlas" / f"{name}.json").write_text(json.dumps(data), encoding="utf-8")
            r = libraries.write(root)
            text = (root / "atlas" / "libraries.md").read_text(encoding="utf-8")
        self.assertEqual(
            [d[0] for d in r["digests"]],
            ["Mathlib", "AI-written proofs (lefttosolve.com)", "Archive of Formal Proofs"],
        )
        self.assertIn("| Mathlib | Lean 4 | theorems | 100 | 5 | 25.0% | [README.md](README.md) |", text)
        self.assertIn("Mathlib against AFP, over 4 subjects: Spearman 1.0", text)


if __name__ == "__main__":
    unittest.main()
