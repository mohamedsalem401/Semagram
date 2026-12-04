import unittest

from semagram import tree

GOOD = """\
tree tiny
title: A tiny tree
claim: two plus two is four
goal: 2 + 2 = 4

node halves back
  says: two plus two is two twos
  gives: goal
  statement: 2 + 2 = 2 * 2

node table fwd
  says: the two times table
  gives: halves
  lean: Nat.two_mul

node arith fwd
  says: arithmetic decides it
  gives: goal
  tactic: decide
"""


class TreeTests(unittest.TestCase):
    def test_parses_both_ends_and_the_goal(self):
        t = tree.parse(GOOD)
        self.assertEqual(t.id, "tiny")
        self.assertEqual(t.status, "open")
        self.assertEqual([n.id for n in t.premises("goal")], ["halves", "arith"])
        self.assertEqual(t.nodes["table"].status, "proved")
        self.assertEqual(t.nodes["arith"].status, "tool")
        self.assertEqual(t.nodes["halves"].status, "stated")
        self.assertEqual(t.met(), ["halves"])  # its one premise is known; the goal still waits on it

    def test_reports_every_problem(self):
        bad = GOOD.replace("gives: halves", "gives: nowhere").replace(
            "node halves back", "node halves sideways"
        )
        bad += "\nnode loose fwd\n  says: x\n"
        with self.assertRaises(tree.TreeError) as cm:
            tree.parse(bad)
        text = str(cm.exception)
        for expected in ("`nowhere`, which is not a node", "side `sideways`", "`loose` gives nothing"):
            self.assertIn(expected, text)

    def test_statements_stay_one_term_and_tactics_only_go_forward(self):
        with self.assertRaises(tree.TreeError) as cm:
            tree.parse(GOOD.replace("statement: 2 + 2 = 2 * 2", "statement: True := trivial"))
        self.assertIn(":=", str(cm.exception))
        with self.assertRaises(tree.TreeError) as cm:
            tree.parse(
                GOOD.replace("  gives: goal\n  statement", "  tactic: omega\n  gives: goal\n  statement")
            )
        self.assertIn("only a forward node can be a tactic", str(cm.exception))

    def test_mermaid_draws_both_ends(self):
        m = tree.to_mermaid(tree.parse(GOOD))
        self.assertIn("flowchart BT", m)
        self.assertIn('subgraph g_back ["From the goal, backward"]', m)
        self.assertIn("t_table --> t_halves", m)

    def test_repository_trees_are_valid(self):
        trees, problems = tree.load_all()
        self.assertEqual(problems, [])
        self.assertTrue(any(t.status == "closed" for t in trees))
