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

    def test_tags_come_from_the_vocabulary_and_round_trip(self):
        tagged = GOOD.replace("status: idea", "status: idea\ntags: visual, logical")
        s = sgm.parse(tagged)
        self.assertEqual(s.tags, ["visual", "logical"])
        self.assertEqual(sgm.parse(sgm.dump(s)).tags, ["visual", "logical"])
        with self.assertRaises(sgm.ParseError) as cm:
            sgm.parse(GOOD.replace("status: idea", "status: idea\ntags: pretty"))
        self.assertIn("tag `pretty`", str(cm.exception))

    def test_summary_insight_and_refs_round_trip(self):
        text = (
            GOOD.replace("status: idea", "status: idea\nsummary: what it says\ninsight: the one move")
            + "ref oeis : OEIS A000001 https://oeis.org/A000001\n"
        )
        s = sgm.parse(text)
        self.assertEqual(s.headers["summary"], "what it says")
        self.assertEqual(s.headers["insight"], "the one move")
        self.assertEqual(
            [(r.key, r.text) for r in s.refs], [("oeis", "OEIS A000001 https://oeis.org/A000001")]
        )
        again = sgm.parse(sgm.dump(s))
        self.assertEqual([(r.key, r.text) for r in again.refs], [(r.key, r.text) for r in s.refs])
        self.assertEqual(again.headers["summary"], "what it says")

    def test_refs_need_a_key_and_unique_keys(self):
        with self.assertRaises(sgm.ParseError) as cm:
            sgm.parse(GOOD + "ref a : one\nref a : two\nref Bad Key : three\n")
        text = str(cm.exception)
        self.assertIn("reference `a` is given twice", text)
        self.assertIn("a reference is `ref <key>", text)


PROVED_HEAD = """\
semagram tiny
title: A tiny one
claim: one plus one is two
status: proved
lean: Tiny.one_add_one
statement: 1 + 1 = 2
"""
PROVED_BODY = """
node a object : one
check adds : (List.range 3).sum == 3
"""


class StatementTests(unittest.TestCase):
    def test_reads_statement_uses_and_checks(self):
        s = sgm.parse(PROVED_HEAD + "uses: Tiny.helper, Tiny.other\n" + PROVED_BODY)
        self.assertEqual(s.statement, "1 + 1 = 2")
        self.assertEqual(s.uses, ["Tiny.helper", "Tiny.other"])
        self.assertEqual([(c.name, c.expr) for c in s.checks], [("adds", "(List.range 3).sum == 3")])
        self.assertEqual(sgm.dump(sgm.parse(sgm.dump(s))), sgm.dump(s))

    def test_proved_needs_a_statement_and_a_check(self):
        with self.assertRaises(sgm.ParseError) as cm:
            sgm.parse(PROVED_HEAD.replace("statement: 1 + 1 = 2\n", "") + "node a object : one\n")
        self.assertIn("needs a `statement:`", str(cm.exception))
        self.assertIn("needs a `check`", str(cm.exception))

    def test_open_problems_and_importance_round_trip(self):
        refs = "ref oeis : OEIS A000001\nref first : someone else\n"
        lines = (
            "problem proved oeis open 2026-12-04 after first : The conjecture\n"
            "problem reduced oeis closed 2026-12-01 : Another one\n"
            "problem disproved oeis open 2026-12-03 also first : A third\n"
            "problem proved oeis open 2026-12-05 after first also oeis : A fourth\n"
            "problem proved oeis open 2026-12-05 : A fifth\n"
        )
        s = sgm.parse(PROVED_HEAD + "importance: major\n" + PROVED_BODY + refs + lines)
        self.assertEqual(s.importance, "major")
        got = [(p.outcome, p.source, p.at_source, p.seen, p.after, p.also, p.text) for p in s.open_problems]
        self.assertEqual(
            got,
            [
                ("proved", "oeis", "open", "2026-12-04", "first", "", "The conjecture"),
                ("reduced", "oeis", "closed", "2026-12-01", "", "", "Another one"),
                ("disproved", "oeis", "open", "2026-12-03", "", "first", "A third"),
                ("proved", "oeis", "open", "2026-12-05", "first", "oeis", "A fourth"),
                ("proved", "oeis", "open", "2026-12-05", "", "", "A fifth"),
            ],
        )
        self.assertEqual([p.settled for p in s.open_problems], [True, False, True, True, True])
        self.assertEqual([p.first_here for p in s.open_problems], [False, False, False, False, True])
        self.assertEqual(sgm.dump(sgm.parse(sgm.dump(s))), sgm.dump(s))

    def test_only_lean_settles_an_open_problem(self):
        text = (
            PROVED_HEAD.replace("status: proved", "status: tested")
            + PROVED_BODY
            + "ref oeis : OEIS\nproblem solved oeis maybe 04-12-2026 after nobody : It\n"
        )
        with self.assertRaises(sgm.ParseError) as cm:
            sgm.parse(text)
        said = str(cm.exception)
        for part in [
            "outcome `solved` is not one of",
            "`maybe` must say what the source says now",
            "is not a date",
            "problem names `nobody`, which is not a `ref` line",
            "needs status proved or explained",
        ]:
            self.assertIn(part, said)
        with self.assertRaises(sgm.ParseError) as cm:
            sgm.parse(GOOD + "problem proved oeis : too short\n")
        self.assertIn("a problem is `problem <proved|disproved|reduced>", str(cm.exception))

    def test_the_top_tiers_are_kept_for_settled_open_problems(self):
        for tier in ("landmark", "major"):
            with self.assertRaises(sgm.ParseError) as cm:
                sgm.parse(PROVED_HEAD + f"importance: {tier}\n" + PROVED_BODY)
            self.assertIn("kept for really big results", str(cm.exception))
        with self.assertRaises(sgm.ParseError) as cm:
            sgm.parse(PROVED_HEAD + "importance: huge\n" + PROVED_BODY)
        self.assertIn("importance `huge` is not one of", str(cm.exception))
        self.assertEqual(sgm.parse(PROVED_HEAD + "importance: notable\n" + PROVED_BODY).importance, "notable")

    def test_statement_and_checks_must_stay_one_lean_term(self):
        for bad in ("True := trivial", "(1 = 1", "1 = 1) #eval 3", "(IO.println 1).toBaseIO", "run_cmd foo"):
            self.assertIsNotNone(sgm.unsafe_lean(bad), bad)
        self.assertIsNone(sgm.unsafe_lean("∀ n : Nat, (fun k => [k]) n = ⟨n, []⟩.1 :: []"))
        with self.assertRaises(sgm.ParseError) as cm:
            sgm.parse(PROVED_HEAD + PROVED_BODY + "check sneaky : true) #eval (1\n")
        self.assertIn("is not allowed", str(cm.exception))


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
