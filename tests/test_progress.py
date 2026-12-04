import json
import shutil

from semagram import paths, progress
from tests.test_walkthrough import REPO, ScratchRoot


class ProgressTests(ScratchRoot):
    def setUp(self):
        super().setUp()
        shutil.copytree(REPO / "loop", self.root / "loop")
        shutil.copytree(REPO / "semagrams", self.root / "semagrams")

    def write(self, rel, data):
        (self.root / rel).write_text(json.dumps(data), encoding="utf-8")

    def test_the_repository_plan_is_valid(self):
        self.assertEqual(progress.problems_in_plan(), [])

    def test_build_reads_every_section_from_files(self):
        b = progress.build()
        self.assertIn("Lean", b["about"])
        self.assertGreater(b["counts"]["theorems"], 0)
        self.assertEqual(b["counts"]["semagrams"], len(list(paths.semagrams().glob("*.sgm"))))
        self.assertEqual(sum(d["weight"] for d in b["directions"]["directions"]), 100)
        names = [d["name"] for f in b["lean"] for d in f["decls"]]
        self.assertIn("Semagram.Telescope.sumRange_sub", names)
        self.assertIn("telescoping", [m["id"] for m in b["methods"]])

    def test_lean_docs_attach_to_their_declaration_only(self):
        lean = {d["name"]: d for f in progress.lean_library() for d in f["decls"]}
        self.assertIn("never goes down", lean["Semagram.Telescope.le_of_mono"]["doc"])
        self.assertNotIn("sumRange f n", lean["Semagram.Telescope.le_of_mono"]["doc"])

    def test_plan_problems_are_reported(self):
        self.write(
            "loop/directions.json",
            {
                "directions": [
                    {"id": "a", "title": "A", "why": "w", "weight": 60},
                    {"id": "a", "title": "B", "weight": 30},
                ]
            },
        )
        self.write(
            "loop/hypotheses.json",
            {
                "hypotheses": [
                    {"id": "H1", "claim": "c", "test": "t", "direction": "zzz", "status": "open"},
                    {"id": "H1", "claim": "c", "status": "supported"},
                    {"id": "H3", "claim": "c", "test": "t", "direction": "a", "status": "maybe"},
                ]
            },
        )
        out = "\n".join(progress.problems_in_plan())
        for expected in (
            "add up to 100",
            "share an id",
            "B: needs a title and a why".replace("B", "a"),
            "direction 'zzz'",
            "used twice",
            "needs its evidence",
            "the test that would settle it",
            "status must be one of",
        ):
            self.assertIn(expected, out)
