import tempfile
import unittest
from pathlib import Path

from semagram import papers

PAGE = """<?xml version="1.0" encoding="UTF-8"?>
<OAI-PMH xmlns="http://www.openarchives.org/OAI/2.0/">
<ListRecords>
<record><header><identifier>oai:arXiv.org:2501.00001</identifier></header>
<metadata><arXiv xmlns="http://arxiv.org/OAI/arXiv/">
<id>2501.00001</id><created>2025-01-01</created>
<title>A pigeonhole   proof</title>
<categories>math.CO math.NT</categories>
<msc-class>05A15</msc-class>
<abstract>We prove it by induction and a generating function.</abstract>
</arXiv></metadata></record>
<record><header status="deleted"><identifier>oai:arXiv.org:2501.00002</identifier></header></record>
<resumptionToken cursor="0">{token}</resumptionToken>
</ListRecords>
</OAI-PMH>
"""


def rec(i, cats, text=""):
    return {"id": f"x{i}", "title": "", "abstract": text, "categories": cats, "msc": "", "created": ""}


class PaperTests(unittest.TestCase):
    def test_parse_page_skips_deleted_records(self):
        [r] = papers.parse_page(PAGE.format(token="").encode())
        self.assertEqual(r["id"], "2501.00001")
        self.assertEqual(r["title"], "A pigeonhole proof")
        self.assertEqual(r["categories"], ["math.CO", "math.NT"])

    def test_tools_named(self):
        named = papers.tools_in("A pigeonhole proof. We prove it by induction and a generating function.")
        self.assertEqual(set(named), {"pigeonhole", "induction", "generating functions"})
        self.assertEqual(papers.tools_in("Inductive limits of C*-algebras"), [])

    def test_harvest_follows_tokens_and_resumes(self):
        answers = [PAGE.format(token="abc").encode(), PAGE.format(token="").encode()]
        asked = []

        def opener(url):
            asked.append(url)
            return answers[len(asked) - 1]

        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            self.assertEqual(papers.harvest("math", "2025-01-01", pause=0, opener=opener, out=out), 2)
            self.assertIn("set=math", asked[0])
            self.assertIn("resumptionToken=abc", asked[1])
            self.assertEqual((out / "next.txt").read_text(encoding="utf-8").strip(), "done")
            papers.harvest("math", "2025-01-01", pause=0, opener=opener, out=out)
            self.assertEqual(len(asked), 2)  # finished: nothing asked again
            self.assertEqual(len(list(papers.records(out))), 1)  # the same paper on two pages, once

    def test_build_counts_fields_tools_and_reach(self):
        recs = [rec(i, ["math.CO"], "by induction") for i in range(10)]
        recs += [rec(10 + i, ["math.NT", "math.CO"], "by induction and a sieve") for i in range(10)]
        recs += [rec(30, ["cs.LG", "math.CO"], "induction")]  # primary not mathematics: left out
        p = papers.build(recs)
        self.assertEqual(p["papers"], 20)
        self.assertEqual(p["fields"]["math.NT"]["cross_listed"], 1.0)
        self.assertEqual(p["fields"]["math.CO"]["cross_listed"], 0.0)
        self.assertEqual(p["tools"]["induction"]["fields_reached"], 2)
        self.assertEqual(p["tools"]["sieve methods"]["fields_reached"], 1)
        self.assertEqual(p["pairs"], [["math.NT", "math.CO", 10]])
        text = papers.markdown(p, {"spearman": None}, "test")
        self.assertIn("| induction | logical | 20 | 2 |", text)
        self.assertNotIn("by induction and", text)  # no abstract text is copied

    def test_spearman(self):
        self.assertEqual(papers.spearman([1, 2, 3, 4], [10, 20, 30, 40]), 1.0)
        self.assertEqual(papers.spearman([1, 2, 3, 4], [4, 3, 2, 1]), -1.0)
        self.assertEqual(papers.spearman([1, 1, 1], [1, 2, 3]), 0.0)


if __name__ == "__main__":
    unittest.main()
