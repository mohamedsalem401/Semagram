import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from semagram import __main__ as cli
from semagram import drafts, monitor, sketch

MERGED = """\
tree sketch
title: Doubling
claim: Adding 2, n times, gives 2n.

node step-up back
  says: double (n + 1) = double n + 2
  gives: goal
  evidence: heart: from the definition
  from: sketcher-induction, sketcher-helper

node base fwd
  says: double 0 = 0
  gives: goal
  evidence: cases: by hand
  from: sketcher-helper
"""


def write(d: Path, name: str, data: object) -> None:
    d.mkdir(parents=True, exist_ok=True)
    text = data if isinstance(data, str) else json.dumps(data)
    (d / name).write_text(text, encoding="utf-8", newline="\n")


def result(job: str, stage: str, cost: float, status: str = "ok", seconds: float = 100.0) -> dict:
    return {"job": job, "stage": stage, "status": status, "seconds": seconds, "spend": {"cost_usd": cost}}


def sketched_cycle(root: Path) -> Path:
    """A finished cycle with the sketch, in which every count the monitor keeps is met once or more."""
    d = root / "C020"
    summary = {
        "outcome": "proved",
        "proofs": [{"job": "prover-helper-r1", "name": "T.main"}],
        "stages": [
            {"stage": "prove", "gate": "prover-induction: the file has no theorem `T.main`"},
            {"stage": "repair 1", "gate": "prover-helper-r1: ... (a draft its `check_lean` passed; ...)"},
        ],
    }  # fmt: skip
    write(
        d, "cycle.json", {"target": "Adding 2, n times.", "options": {"sketch_rounds": 2}, "summary": summary}
    )
    write(d, "sketcher-induction.result.json", result("sketcher-induction", "sketch", 1.0))
    write(d, "prover-induction.result.json", result("prover-induction", "prove", 2.0, "timeout"))
    write(d, "prover-helper.result.json", result("prover-helper", "prove", 3.0))
    write(d, "prover-helper-r1.result.json", result("prover-helper-r1", "repair 1", 1.0))
    write(d, "prover-helper.out.md", "No file, only words.")
    write(d, "prover-helper-r1.out.md", "```lean\nimport Semagram\ntheorem T.main : True := T.lemma\n```\n")
    write(
        d,
        "prover-helper-r1.prompt.md",
        "x\n\nThis is the last file it checked\n\n# Lemmas Lean has already checked in this cycle",
    )
    write(
        d,
        "prover-helper-r1.proof.lean",
        "theorem T.lemma : True := trivial\ntheorem T.main : True := T.lemma\n",
    )
    # The lemma was first proved in another lineage's draft: the pool, used.
    drafts.save(d, "prover-induction", 1, "theorem T.lemma : True := trivial\n")
    tries = [
        {"tool": "skeleton", "ok": False, "joined": False, "holes": 2, "refuted": ["odd"], "seconds": 5.0},
        {"tool": "skeleton", "ok": True, "joined": True, "holes": 2, "refuted": [], "seconds": 7.0},
        {"tool": "check_lean", "ok": False, "compiled": True, "theorems": ["T.lemma"], "seconds": 18.0,
         "draft": "drafts/prover-induction/01.lean"},
    ]  # fmt: skip
    write(d, "prover-induction.tries.jsonl", "".join(json.dumps(t) + "\n" for t in tries))
    write(d, "sketch.r1.tree", MERGED)
    sketch.log(d, "step", key="step-odd", node="odd", refuted=True, rank_by_score=1, rank_written=3)
    sketch.log(d, "step", key="step-base", node="base", refuted=False, rank_by_score=2, rank_written=1)
    return d


class MonitorTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_a_cycle_is_counted_for_every_question(self):
        c = monitor.read_cycle(sketched_cycle(self.root))
        self.assertTrue(c.sketched)
        self.assertEqual((c.spend, c.prove_spend, c.proofs, c.provers), (7.0, 6.0, 1, 3))
        self.assertEqual((c.timeouts, c.no_block), (1, 1))
        self.assertEqual((c.lean_lines, c.refused_lines), (2, 0))
        self.assertEqual((c.tries, c.lean_seconds, c.prover_seconds), (3, 30.0, 100.0))
        self.assertEqual((c.skeletons, c.joined, c.holes, c.refuted_holes), (2, 1, 4, 1))
        self.assertEqual((c.from_drafts, c.checkpoints, c.pool_offered, c.pool_used), (1, 1, 1, 1))
        self.assertEqual((c.merged_steps, c.shared_steps), (2, 1))
        self.assertEqual(c.refuted_steps, [{"node": "odd", "by_score": 1, "written": 3}])

    def test_the_page_puts_each_arm_and_question_side_by_side(self):
        sketched_cycle(self.root)
        old = self.root / "C004"  # before the sketch, the tries' times and the drafts
        write(old, "cycle.json", {"target": "Cubes.", "options": {}, "summary": {"outcome": "unproved"}})
        write(old, "prover-induction.result.json", result("prover-induction", "prove", 4.0))
        data = monitor.watch([self.root, self.root / "missing"])
        self.assertEqual([c["name"] for c in data["cycles"]], ["C004", "C020"])
        arms = data["summary"]["arms"]
        self.assertEqual(
            arms["sketch"], {"cycles": 1, "proved": 1, "prove_spend": 6.0, "prove_spend_per_proof": 6.0}
        )
        self.assertEqual(arms["no sketch"]["prove_spend_per_proof"], None)  # no proof: no ratio
        self.assertEqual(
            data["summary"]["h26"], {"refuted_steps": 1, "score_earlier": 1, "written_earlier": 0}
        )
        page = monitor.report(data)
        for row in (
            "| sketch | 1 | 1 | $6.00 | $6.00 |",
            "| no sketch | 1 | 0 | $4.00 | — |",
            "| 2 / 1; 4 / 1 |",
            "| 30% over 3 tries; median try 7.0 s |",
            "| 1 of 2 |",
            "| C020 | yes | proved |",
        ):
            self.assertIn(row, page)

    def test_the_command_writes_the_page_and_its_data(self):
        sketched_cycle(self.root)
        out = self.root / "out" / "monitor.md"
        with redirect_stdout(io.StringIO()) as said:
            self.assertEqual(cli.main(["monitor", "--cycles", str(self.root), "--out", str(out)]), 0)
        self.assertIn(
            "1 cycles; 3 Lean tries, 2 skeletons, 1 proofs from drafts, 1 that use the pool", said.getvalue()
        )
        self.assertIn("# The proof search, watched", out.read_text(encoding="utf-8"))
        self.assertEqual(
            json.loads(out.with_suffix(".json").read_text(encoding="utf-8"))["cycles"][0]["name"], "C020"
        )
        with redirect_stdout(io.StringIO()):
            self.assertEqual(cli.main(["monitor", "--cycles"]), 2)


if __name__ == "__main__":
    unittest.main()
