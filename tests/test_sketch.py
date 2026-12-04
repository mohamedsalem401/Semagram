import tempfile
import unittest
from pathlib import Path

from semagram import sketch, tree

SKETCH = """\
tree sketch
title: Doubling
claim: Adding 2, n times, gives 2n.

node step-up back
  says: double (n + 1) = double n + 2, so each step adds two
  gives: goal
  evidence: heart: from the definition

node base fwd
  says: double 0 = 0
  gives: goal
  evidence: cases: by hand

node odd back
  says: double n is odd for n >= 1
  gives: step-up
  evidence: heart: a guess

node by-table back
  says: double n is the n-th entry of the two times table
  gives: goal
  alt: step-up
  evidence: numbers: the interpolator, up to 40
"""


def block(text: str) -> str:
    return f"A picture first.\n\n```tree\n{text}```\n"


class ReadTests(unittest.TestCase):
    def test_a_sketch_is_read_and_each_step_says_who_proposed_it(self):
        t, why = sketch.read_tree(block(SKETCH), "sketcher-induction")
        self.assertEqual(why, "")
        self.assertEqual([n.id for n in sketch.steps_of(t)], ["step-up", "base", "odd", "by-table"])
        self.assertEqual({n.by for n in sketch.steps_of(t)}, {"sketcher-induction"})
        self.assertEqual(t.nodes["by-table"].alt, "step-up")

    def test_the_loop_gives_the_title_and_claim_an_agent_leaves_out(self):
        bare = SKETCH.replace("title: Doubling\n", "").replace("claim: Adding 2, n times, gives 2n.\n", "")
        t, why = sketch.read_tree(block(bare), "sketcher-helper", "The sketch", "the  target\n claim")
        self.assertEqual(why, "")
        self.assertEqual((t.title, t.headers["claim"]), ("The sketch", "the target claim"))

    def test_only_lean_marks_a_step_checked_or_proved(self):
        for bad in (
            SKETCH.replace("evidence: cases: by hand", "evidence: checked: trust me"),
            SKETCH.replace("evidence: cases: by hand", "evidence: lean: trust me"),
            SKETCH.replace("evidence: cases: by hand", "evidence: cases: by hand\n  lean: Nat.two_mul"),
            SKETCH.replace("claim: Adding", "goal: 2 = 2\nlean: Nat.two_mul\nclaim: Adding"),
        ):
            t, why = sketch.read_tree(block(bad), "sketcher")
            self.assertIsNone(t)
            self.assertIn("only", why)

    def test_every_step_says_why_it_is_believed(self):
        t, why = sketch.read_tree(block(SKETCH.replace("  evidence: cases: by hand\n", "")), "sketcher")
        self.assertIsNone(t)
        self.assertIn("step `base` needs `evidence:`", why)
        self.assertIn("no ```tree block", sketch.read_tree("No tree here.", "sketcher")[1])
        self.assertIn("does not parse", sketch.read_tree(block("tree x\nnonsense\n"), "sketcher")[1])

    def test_verdicts(self):
        self.assertEqual(sketch.parse_verdict("**settled** — complete."), ("settled", "complete"))
        self.assertEqual(
            sketch.parse_verdict("revise: the base case is missing"), ("revise", "the base case is missing")
        )
        self.assertEqual(sketch.parse_verdict("Settledness is unclear."), ("", ""))


class ScoreTests(unittest.TestCase):
    def test_the_most_at_stake_and_least_checked_go_first(self):
        t, _ = sketch.read_tree(block(SKETCH), "sketcher")
        order = sketch.scores(t)
        # odd: two nodes rest on it, by heart (3 x 3); step-up: one, by heart (2 x 3); then the rest (2 x 2)
        self.assertEqual(
            [(s["node"], s["score"]) for s in order],
            [("odd", 9), ("step-up", 6), ("base", 4), ("by-table", 4)],
        )
        self.assertEqual(sketch.load(t, "odd"), 2)

    def test_a_doubt_raises_a_step_and_refuted_or_checked_steps_drop_out(self):
        t, _ = sketch.read_tree(block(SKETCH), "sketcher")
        t.nodes["base"].doubt = "is double 0 really 0?"
        t.nodes["odd"].refuted = "double 1 = 2"
        t.nodes["step-up"].evidence = "checked: Lean decided 1 small-case check(s)"
        self.assertEqual([s["node"] for s in sketch.scores(t)], ["base", "by-table"])
        self.assertEqual(sketch.scores(t)[0]["weakness"], 2 + sketch.DOUBTED)


class TreeTests(unittest.TestCase):
    def test_the_new_keys_round_trip_and_a_refuted_node_counts_for_nothing(self):
        t, _ = sketch.read_tree(block(SKETCH), "sketcher")
        t.nodes["odd"].refuted = "double 1 = 2"
        again = tree.parse(tree.to_text(t))
        self.assertEqual(tree.to_json(again)["nodes"], tree.to_json(t)["nodes"])
        self.assertEqual(again.nodes["odd"].status, "refuted")
        self.assertIn("classDef refuted", tree.to_mermaid(again))

    def test_an_alternative_that_is_known_meets_the_goal(self):
        text = SKETCH.replace("  evidence: numbers: the interpolator, up to 40\n", "  tactic: decide\n")
        text = text.replace("node by-table back", "node by-table fwd").replace(
            "node odd back", "node odd fwd"
        )
        t = tree.parse(
            text.replace("  evidence: heart: a guess\n", "  lean: Nat.two_mul\n").replace(
                "node base fwd", "node base fwd\n  tactic: rfl"
            )
        )
        self.assertIn("goal", t.met())  # step-up is not known, but its alternative by-table is

    def test_bad_evidence_and_alternatives_are_reported(self):
        bad = SKETCH.replace("evidence: cases: by hand", "evidence: vibes").replace(
            "alt: step-up", "alt: nowhere"
        )
        with self.assertRaises(tree.TreeError) as e:
            tree.parse(bad)
        self.assertTrue(any("evidence starts with one of" in p for p in e.exception.problems))
        self.assertTrue(any("alternative to `nowhere`" in p for p in e.exception.problems))


class BranchTests(unittest.TestCase):
    def test_the_union_keeps_every_branch_under_its_sketcher(self):
        a, _ = sketch.read_tree(block(SKETCH), "sketcher-induction")
        b, _ = sketch.read_tree(block(SKETCH), "sketcher-helper")
        u = sketch.union({"sketcher-induction": a, "sketcher-helper": b}, "All", "the claim")
        self.assertEqual(len(sketch.steps_of(u)), 8)
        n = u.nodes["sketcher-helper--odd"]
        self.assertEqual((n.gives, n.by), (["sketcher-helper--step-up"], "sketcher-helper"))
        self.assertEqual(u.nodes["sketcher-helper--by-table"].alt, "sketcher-helper--step-up")
        tree.parse(tree.to_text(u))  # it is a tree like any other

    def test_the_log_keeps_each_event_once(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            sketch.log(d, "sketch", key="sketcher-induction", round=1)
            sketch.log(d, "sketch", key="sketcher-induction", round=1)  # a resume reads the job back
            sketch.log(d, "merge", key="sketcher-induction", round=1)
            self.assertEqual([e["event"] for e in sketch.events(d)], ["sketch", "merge"])

    def test_steps_are_read_from_their_block(self):
        answer = (
            "```steps\nstep odd\n  statement: ∀ n : Nat, 1 ≤ n → n % 2 = 1\n"
            "  check small : (List.range 5).all fun n => n == 0 || n % 2 == 1\n"
            "step base\n  statement: 0 = 0\n```"
        )
        steps = sketch.read_steps(answer)
        self.assertEqual([s.node for s in steps], ["odd", "base"])
        self.assertEqual(steps[0].checks, [("small", "(List.range 5).all fun n => n == 0 || n % 2 == 1")])
        self.assertEqual(steps[1].checks, [])


if __name__ == "__main__":
    unittest.main()
