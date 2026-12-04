import json
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from semagram import news

PROVED = (Path(__file__).parent.parent / "semagrams" / "a173644.sgm").read_text(encoding="utf-8")
IDEA = "semagram t\ntitle: A guess\nclaim: It might hold.\nstatus: idea\n\nnode guess claim : it might hold\n"


def item(tier, link, date="2026-12-04", **more):
    return {"date": date, "tier": tier, "title": f"{tier} {link}", "link": link, "why": "Because.", **more}


class TierTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / "semagrams").mkdir()
        (self.root / "semagrams" / "s.sgm").write_text(PROVED, encoding="utf-8")
        (self.root / "semagrams" / "t.sgm").write_text(IDEA, encoding="utf-8")
        (self.root / "atlas.md").write_text("# A digest\n", encoding="utf-8")
        patcher = mock.patch.object(news.paths, "root", return_value=self.root)
        patcher.start()
        self.addCleanup(patcher.stop)

    def test_each_tier_is_held_to_its_rule(self):
        items = [
            item("notable", "atlas.md"),
            item("silver", "semagrams/t.sgm"),  # progress need not be proved
            item("gold", "semagrams/s.sgm"),
            item("gold", "semagrams/t.sgm"),  # not passed by Lean
            item("gold", "atlas.md"),  # not a semagram
            item("platinum", "semagrams/s.sgm"),  # no search for an earlier solution
            item("diamond", "semagrams/s.sgm", searched="arXiv, MathOverflow"),  # no list
            item("bronze", "atlas.md"),
            item("notable", "missing.md", date="4 Dec"),
        ]
        found = news.problems(items)
        self.assertEqual(len(found), 7, found)
        self.assertIn("item 4 (gold semagrams/t.sgm): gold needs a semagram that Lean has passed", found[0])
        self.assertIn("item 5", found[1])
        self.assertIn("platinum needs `searched`", found[2])
        self.assertIn("diamond needs `list`", found[3])
        self.assertIn("tier must be one of", found[4])
        self.assertIn("needs a date", found[5])
        self.assertIn("'missing.md', which does not exist", found[6])

    def test_ranked_by_tier_then_newest_and_written(self):
        items = [
            item("notable", "atlas.md", date="2026-12-05"),
            item("gold", "semagrams/s.sgm", date="2026-12-01"),
            item("notable", "atlas.md", date="2026-12-06"),
            item("platinum", "semagrams/s.sgm", searched="the OEIS entry, arXiv, Mathlib"),
        ]
        order = [(n["tier"], n["date"]) for n in news.ranked(items)]
        self.assertEqual(
            order,
            [
                ("platinum", "2026-12-04"),
                ("gold", "2026-12-01"),
                ("notable", "2026-12-06"),
                ("notable", "2026-12-05"),
            ],
        )
        (self.root / "loop").mkdir()
        (self.root / "loop" / "news.json").write_text(json.dumps({"news": items}), encoding="utf-8")
        text = news.write()
        self.assertEqual((self.root / "NEWS.md").read_text(encoding="utf-8"), text)
        self.assertIn("## Diamond\n\nNothing yet.", text)
        self.assertIn("Searched for an earlier solution: the OEIS entry, arXiv, Mathlib", text)


if __name__ == "__main__":
    unittest.main()


class SiteOrderTests(unittest.TestCase):
    def test_latest_puts_the_newest_day_first_then_the_higher_tier(self):
        items = [
            {"date": "2026-12-03", "tier": "gold", "title": "a"},
            {"date": "2026-12-04", "tier": "notable", "title": "b"},
            {"date": "2026-12-04", "tier": "silver", "title": "c"},
            {"date": "2026-12-04", "tier": "notable", "title": "d"},
        ]
        self.assertEqual([n["title"] for n in news.latest(items)], ["c", "b", "d", "a"])

    def test_anchors_are_stable_and_unique(self):
        same = {"date": "2026-12-04", "title": "Same, title!"}
        items = [same, same, {"date": "2026-12-05", "title": "x" * 80}]
        self.assertEqual(
            news.anchors(items),
            ["2026-12-04-same-title", "2026-12-04-same-title-2", "2026-12-05-" + "x" * 48],
        )
