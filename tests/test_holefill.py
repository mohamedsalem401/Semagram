import unittest

from semagram import holefill, holes

FILE = """\
import Semagram.Sums

namespace Demo

/-- Twice a number. -/
def double (n : Nat) : Nat := n + n

/-- The first fact. -/
theorem double_eq (n : Nat) : double n = 2 * n := by
  unfold double
  omega

/-- Uses it. -/
theorem uses (n : Nat) (h : 0 < n) : 1 ≤ double n ∧ double n = 2 * n := by
  have p : 0 < double n := by
    unfold double
    omega
  constructor
  · exact p
  · unfold double
    omega

end Demo
"""


def hole_with(text: str) -> holes.Hole:
    return next(h for h in holes.find_holes(FILE, "Demo.lean") if text in h.block)


class ContextTest(unittest.TestCase):
    def test_condense_keeps_definitions_and_statements_only(self):
        out = holefill.condense(FILE)
        self.assertIn("def double (n : Nat) : Nat := n + n", out)
        self.assertIn("theorem double_eq (n : Nat) : double n = 2 * n", out)
        self.assertNotIn("unfold double", out)  # no proof
        self.assertNotIn("Twice a number", out)  # no doc comment
        self.assertNotIn("import", out)

    def test_declaration_start_takes_the_doc_comment(self):
        start = holefill.declaration_start(FILE, hole_with("unfold double\n    omega"))
        self.assertTrue(FILE[start:].startswith("/-- Uses it. -/\ntheorem uses"))

    def test_as_written_cuts_blocks_back_to_column_zero(self):
        self.assertEqual(holefill.as_written(FILE, hole_with("exact p")), "exact p")
        self.assertEqual(
            holefill.as_written(FILE, hole_with("unfold double\n    omega")), "unfold double\nomega"
        )
        have = next(h for h in holes.find_holes(FILE) if h.kind == "have")
        self.assertEqual(holefill.as_written(FILE, have), "unfold double\nomega")

    def test_with_block_round_trips_the_original(self):
        for hole in holes.find_holes(FILE, "Demo.lean"):
            self.assertEqual(holefill.with_block(FILE, hole, holefill.as_written(FILE, hole)), FILE, hole.id)

    def test_with_block_indents_a_model_answer(self):
        have = next(h for h in holes.find_holes(FILE) if h.kind == "have")
        out = holefill.with_block(FILE, have, "simp [double]\nomega")
        self.assertIn("have p : 0 < double n := by\n    simp [double]\n    omega\n  constructor", out)
        out = holefill.with_block(FILE, have, "  omega  ")
        self.assertIn("have p : 0 < double n := by omega\n  constructor", out)
        bullet = hole_with("exact p")
        out = holefill.with_block(FILE, bullet, "apply Nat.succ_le_of_lt\nexact p")
        self.assertIn("  · apply Nat.succ_le_of_lt\n    exact p\n  · unfold", out)


class RestatedTest(unittest.TestCase):
    def test_have_name_and_restates(self):
        have = next(h for h in holes.find_holes(FILE) if h.kind == "have")
        self.assertEqual(holefill.have_name(FILE, have), "p")
        self.assertEqual(holefill.have_name(FILE, hole_with("exact p")), "")
        self.assertTrue(holefill.restates("-- first\nhave p : 0 < double n := by\n  omega", "p"))
        self.assertFalse(holefill.restates("have q : 0 < n := by omega\nomega", "p"))
        self.assertFalse(holefill.restates("omega", "p"))
        self.assertTrue(holefill.restates("have : 0 < n := by\n  omega", "this"))
        self.assertFalse(holefill.restates("have p : 0 < n := by omega", "this"))
        self.assertFalse(holefill.restates("haveI : Foo := x", "this"))
        self.assertFalse(holefill.restates("have p : 0 < n := by omega", ""))


class AnswerTest(unittest.TestCase):
    def test_take_block(self):
        answer = "Idea first.\n```lean\nby\n  intro x\n  omega\n```\nDone."
        self.assertEqual(holefill.take_block(answer), "intro x\nomega")
        self.assertEqual(holefill.take_block("FALSE: n could be 0"), "")
        self.assertEqual(holefill.take_block("```\nsimp\n```\n```lean\nomega\n```"), "omega")

    def test_prompt_carries_earlier_tries_and_errors(self):
        first = holefill.Attempt(k=1, answer="", block="simp", status="error", errors=["unsolved goals"])
        text = holefill.prompt("⊢ 1 ≤ n", "theorem t := by\n  ?hole", "def f := 1", [first])
        self.assertIn("## Your try 1\n```lean\nsimp\n```\nLean said:\n```\nunsolved goals\n```", text)
        self.assertIn("change the idea", text)
        self.assertNotIn("## Your try", holefill.prompt("⊢ True", "x", "", []))

    def test_summary_and_bars(self):
        def fill(closed, tries, lines=1, hole="Demo.lean:1"):
            ts = [{"status": s, "cost_usd": 0.01, "lean_seconds": 30.0} for s in tries]
            return {"hole": hole, "closed": closed, "tries": ts, "lines": lines, "cap": 40.0}

        left_out = sorted(holefill.NOT_COUNTED)[0]

        s = holefill.summarize(
            [
                fill(True, ["closed"]),
                fill(True, ["error", "closed"], 5),
                fill(False, ["false-claim"] + ["error"] * 3),
                fill(True, ["closed"], hole=left_out),
            ]
        )
        self.assertEqual((s["holes"], s["closed"], s["false_claims"]), (3, 2, 1))
        self.assertEqual(s["not_counted"], {left_out: True})
        self.assertEqual(s["closed_past_replay_cap"], 0)
        self.assertEqual(holefill.try_cap(35.0), 120.0)
        self.assertEqual(holefill.try_cap(50.0), 150.0)
        self.assertEqual(s["closed_on_try"], {1: 1, 2: 1, 3: 0, 4: 0})
        self.assertEqual(s["closed_by_size"]["4-9"], [1, 1])
        self.assertIn("second rung", holefill.verdict(0.5))
        self.assertIn("not enough alone", holefill.verdict(0.25))
        self.assertIn("does not carry", holefill.verdict(0.24))


if __name__ == "__main__":
    unittest.main()
