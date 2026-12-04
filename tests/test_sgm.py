import unittest
from pathlib import Path

from semagram import sgm

REPO = Path(__file__).resolve().parent.parent

GOOD = """\
# a comment
semagram tiny
title: A tiny one
claim: one plus one is two
status: idea

node a object : one
node b quantity : two: the answer
edge a -> b doubles : add one to itself
step a,b : look : then count
match other same-shape : nothing really
"""


class ParseTests(unittest.TestCase):
    def test_parses_every_kind_of_line(self):
        s = sgm.parse(GOOD)
        self.assertEqual(s.id, "tiny")
        self.assertEqual(s.title, "A tiny one")
        self.assertEqual([n.id for n in s.nodes], ["a", "b"])
        self.assertEqual(s.nodes[1].text, "two: the answer")  # colons in prose survive
        self.assertEqual((s.edges[0].src, s.edges[0].dst, s.edges[0].relation), ("a", "b", "doubles"))
        self.assertEqual(s.steps[0].nodes, ["a", "b"])
        self.assertEqual(s.steps[0].text, "look : then count")
        self.assertEqual(s.matches[0].target, "other")

    def test_dump_round_trips(self):
        s = sgm.parse(GOOD)
        again = sgm.parse(sgm.dump(s))
        self.assertEqual(sgm.dump(again), sgm.dump(s))
        self.assertEqual(again.edges, s.edges)

    def test_reports_every_problem_at_once(self):
        bad = GOOD.replace("status: idea", "status: proved").replace("edge a -> b", "edge a -> zz")
        bad += "node a picture : again\nwhat is this\n"
        with self.assertRaises(sgm.ParseError) as cm:
            sgm.parse(bad, "x.sgm")
        text = str(cm.exception)
        self.assertIn("cannot read this line", text)
        self.assertIn("`zz`, which is not a node", text)
        self.assertIn("defined twice", text)
        self.assertIn("needs a `lean:` declaration", text)

    def test_first_line_must_name_the_semagram(self):
        with self.assertRaises(sgm.ParseError):
            sgm.parse("title: no id\n")

    def test_rejects_unknown_kinds_and_statuses(self):
        with self.assertRaises(sgm.ParseError) as cm:
            sgm.parse(GOOD.replace("node a object", "node a blob").replace("status: idea", "status: done"))
        self.assertIn("node kind `blob`", str(cm.exception))
        self.assertIn("status `done`", str(cm.exception))


class LibraryTests(unittest.TestCase):
    def test_repository_semagrams_are_valid_and_linked(self):
        sgs, problems = sgm.load_dir(REPO / "semagrams")
        self.assertEqual([str(p) for p in problems], [])
        self.assertGreaterEqual(len(sgs), 4)

    def test_shape_overlap_finds_the_layering_pattern(self):
        sgs, _ = sgm.load_dir(REPO / "semagrams")
        by = {s.id: s for s in sgs}
        cubes = by["cubes-from-triangles"]
        ranked = sorted((s for s in sgs if s.id != cubes.id), key=lambda s: -sgm.shape_overlap(cubes, s))
        self.assertEqual(ranked[0].id, "odd-squares")
        self.assertEqual(sgm.shape_overlap(cubes, cubes), 1.0)

    def test_mermaid_ids_avoid_keywords(self):
        s = sgm.parse(
            GOOD.replace("node a object", "node end object")
            .replace("edge a ->", "edge end ->")
            .replace("step a,b", "step end,b")
        )
        out = sgm.to_mermaid(s)
        self.assertIn("n_end", out)
        self.assertNotIn("\n  end", out)


if __name__ == "__main__":
    unittest.main()
