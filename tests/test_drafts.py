import json
import tempfile
import unittest
from pathlib import Path

from semagram import drafts, swarm

JOB = "prover-induction"


def logged(d: Path, job: str, *entries: dict) -> None:
    """Each entry as `leantool._try` logs it, with its draft saved first."""
    with (d / f"{job}.tries.jsonl").open("a", encoding="utf-8", newline="\n") as log:
        for e in entries:
            n = len(swarm.tries(d, job)) + 1
            draft = drafts.save(d, job, n, e.pop("code", f"-- try {n}\n"))
            log.write(json.dumps({"time": "t", "tool": "check_lean", "n": n, "draft": draft, **e}) + "\n")
            log.flush()


class DraftTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.d = Path(tmp.name) / "C001"
        self.d.mkdir()

    def test_every_try_is_kept_and_the_last_is_handed_back(self):
        self.assertIsNone(drafts.last(self.d, JOB))
        logged(
            self.d,
            JOB,
            {"ok": False, "error": "line 3: unsolved goals", "code": "first"},
            {"ok": False, "error": "line 9: Type mismatch", "code": "second"},
        )
        self.assertEqual((self.d / "drafts" / JOB / "02.lean").read_text(encoding="utf-8"), "second")
        code, entry = drafts.last(self.d, JOB)
        self.assertEqual((code, entry["n"], entry["error"]), ("second", 2, "line 9: Type mismatch"))
        (self.d / "drafts" / JOB / "02.lean").unlink()  # a draft that is gone is skipped, not an error
        self.assertEqual(drafts.last(self.d, JOB)[0], "first")

    def test_only_proofs_check_lean_passed_count_newest_first(self):
        logged(
            self.d,
            JOB,
            {"ok": True, "error": "", "code": "older proof"},
            {"ok": False, "error": "no", "code": "broken"},
            {"ok": True, "error": "", "tool": "skeleton", "code": "a plan"},
            {"ok": True, "error": "", "code": "newer proof"},
        )
        self.assertEqual(drafts.passed(self.d, JOB), ["newer proof", "older proof"])

    def test_the_pool_offers_each_job_s_newest_clean_lemmas(self):
        logged(
            self.d,
            JOB,
            {"ok": False, "error": "", "compiled": True, "theorems": ["A.given", "A.old"]},
            {"ok": False, "error": "", "compiled": True, "theorems": ["A.given", "A.new"]},
            {"ok": False, "error": "line 4", "compiled": False, "theorems": []},
        )
        logged(self.d, "prover-helper", {"ok": False, "error": "", "compiled": True, "theorems": ["A.given"]})
        found = drafts.pool(self.d, [JOB, "prover-helper", "prover-absent"], {"A.given"})
        self.assertEqual(found, [{"job": JOB, "draft": f"drafts/{JOB}/02.lean", "theorems": ["A.new"]}])
        note = drafts.pool_note(self.d, found)
        self.assertIn(f"{self.d.resolve().as_posix()}/drafts/{JOB}/02.lean", note)
        self.assertIn("`A.new`", note)
        self.assertIn("checks your file again", note)
        self.assertEqual(drafts.pool_note(self.d, []), "")

    def test_a_checkpoint_says_what_lean_said_of_the_draft(self):
        note = drafts.checkpoint_note(
            "theorem t : True := trivial", {"n": 7, "error": "line 2: oops"}, "Why."
        )
        for part in ("Why.", "(try 7)", "Lean refused it: line 2: oops", "theorem t : True := trivial"):
            self.assertIn(part, note)
        self.assertIn("Lean passed it", drafts.checkpoint_note("x", {"ok": True}, "Why."))


if __name__ == "__main__":
    unittest.main()
