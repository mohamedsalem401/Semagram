import json
import re
import shutil
import tempfile
import unittest
import xml.etree.ElementTree as ET
from pathlib import Path

from semagram import lean, sgm, website

try:
    lean.find_tool("lake")
    HAVE_LEAN = True
except lean.LeanNotFoundError:
    HAVE_LEAN = False

REPO = Path(__file__).resolve().parent.parent
BASE = "https://example.org/semagram/"
REPO_URL = "https://github.com/someone/Semagram"

PROVED = """\
semagram doubling
title: Doubling <b>works</b>
claim: 2 * n = n + n for every n, see OEIS A005843.
summary: Two copies of n make 2n.
insight: Count the copies.
fields: number theory, arithmetic
tags: algebraic
status: proved
level: fact
lean: Semagram.Sums.two_mul_sumTo
statement: ∀ n : Nat, 2 * Semagram.Sums.sumTo n = n * (n + 1)
source: folklore; arXiv:2410.07237 is unrelated
node pair picture : two rows of n dots
node claim claim : 2n = n + n
edge pair -> claim proves : count both rows
step pair : Draw two rows.
step claim : Count them.
match halving same-shape : the other way round
ref oeis : OEIS A005843 https://oeis.org/A005843
check small : (List.range 5).all fun n => 2 * n == n + n
"""

TESTED = """\
semagram halving
title: Halving
claim: n + n halves to n.
fields: number-theory
status: tested
level: method
node whole object : n + n
node half claim : n
edge whole -> half halves : split it
step whole,half : Split it.
match doubling same-shape : the other way round
"""


class SiteTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root = Path(tempfile.mkdtemp(prefix="semagram-site-"))
        (cls.root / "semagrams").mkdir()
        (cls.root / "semagrams" / "doubling.sgm").write_text(PROVED, encoding="utf-8")
        (cls.root / "semagrams" / "halving.sgm").write_text(TESTED, encoding="utf-8")
        cls.out = cls.root / "site"
        cls.written = website.build(cls.out, BASE, REPO_URL, "2026-12-04", root=cls.root)

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.root, ignore_errors=True)

    def page(self, rel: str) -> str:
        return (self.out / rel).read_text(encoding="utf-8")

    def test_every_page_is_written_and_every_internal_link_resolves(self):
        for rel in [
            "index.html",
            "proofs/index.html",
            "proofs/doubling/index.html",
            "proofs/halving/index.html",
            "fields/index.html",
            "fields/number-theory/index.html",
            "fields/arithmetic/index.html",
            "about/index.html",
            "404.html",
            "proofs/doubling/doubling.sgm",
            "proofs/doubling/doubling.lean",
            "proofs/doubling/cite.bib",
            "assets/site.css",
            "assets/site.js",
        ]:
            self.assertTrue((self.out / rel).exists(), rel)
        self.assertEqual(website.check_links(self.out), [])

    def test_the_same_field_spelled_two_ways_is_one_page(self):
        self.assertFalse((self.out / "fields/number theory").exists())
        listing = self.page("fields/number-theory/index.html")
        self.assertIn("proofs/doubling/", listing)
        self.assertIn("proofs/halving/", listing)

    def test_an_entry_reads_like_a_paper(self):
        html = self.page("proofs/doubling/index.html")
        for part in [
            'id="statement"',
            'id="idea"',
            'id="figure"',
            'id="argument"',
            'id="related"',
            'id="lean"',
            'id="sources"',
            'id="cite"',
            "<svg",
            "Theorem.",
            "✓ Checked by Lean",
            "Count the copies.",
        ]:
            self.assertIn(part, html)
        self.assertIn('href="https://oeis.org/A005843"', html)  # the reference is linked
        self.assertIn('href="https://github.com/someone/Semagram/blob/main/lean/Semagram/', html)
        self.assertIn("doubling.lean", html)

    def test_titles_are_escaped_and_carry_no_links(self):
        html = self.page("proofs/doubling/index.html")
        self.assertNotIn("<b>works</b>", html)
        self.assertIn("Doubling &lt;<var>b</var>&gt;works", html)
        h1 = re.search(r"<h1>(.*?)</h1>", html).group(1)
        self.assertNotIn("<a ", h1)

    def test_an_unproved_entry_says_so_and_offers_no_lean_file(self):
        html = self.page("proofs/halving/index.html")
        self.assertIn("Conjecture.", html)
        self.assertIn("Tested on numbers, not proved", html)
        self.assertNotIn('class="seal checked"', html)
        self.assertNotIn('id="lean"', html)
        self.assertFalse((self.out / "proofs/halving/halving.lean").exists())

    def test_links_are_relative_and_the_404_page_absolute(self):
        html = self.page("proofs/doubling/index.html")
        self.assertIn('href="../../assets/site.css"', html)
        self.assertIn(f'<link rel="canonical" href="{BASE}proofs/doubling/">', html)
        self.assertIn(f'href="{BASE}assets/site.css"', self.page("404.html"))

    def test_structured_data_feed_and_sitemap_parse(self):
        html = self.page("proofs/doubling/index.html")
        blocks = re.findall(r'<script type="application/ld\+json">(.*?)</script>', html, re.S)
        article = json.loads(blocks[0])
        self.assertEqual(article["@type"], "ScholarlyArticle")
        self.assertEqual(article["abstract"], "Two copies of n make 2n.")
        feed = ET.fromstring(self.page("feed.xml"))
        self.assertEqual(len(feed.findall("{http://www.w3.org/2005/Atom}entry")), 2)
        urls = ET.fromstring(self.page("sitemap.xml"))
        self.assertIn(f"{BASE}proofs/doubling/", [u[0].text for u in urls])
        self.assertIn("proofs/doubling/doubling.sgm", self.page("llms.txt"))

    def test_json_in_a_script_cannot_close_it(self):
        self.assertNotIn("</", website._json_script({"x": "</script><script>"}))

    def test_the_lean_file_states_the_claim_as_verify_all_does(self):
        text = self.page("proofs/doubling/doubling.lean")
        self.assertIn(
            "example : ∀ n : Nat, 2 * Semagram.Sums.sumTo n = n * (n + 1) := @Semagram.Sums.two_mul_sumTo",
            text,
        )
        self.assertIn("#print axioms Semagram.Sums.two_mul_sumTo", text)
        self.assertIn("#eval (((List.range 5).all fun n => 2 * n == n + n) : Bool)", text)

    def test_check_links_finds_a_broken_link(self):
        bad = self.out / "proofs" / "doubling" / "index.html"
        text = bad.read_text(encoding="utf-8")
        try:
            bad.write_text(
                text.replace("</main>", '<a href="../nowhere/">x</a><a href="#gone">y</a></main>'), "utf-8"
            )
            problems = website.check_links(self.out)
            self.assertTrue(any("../nowhere/ points at nothing" in p for p in problems), problems)
            self.assertTrue(any("#gone is not on the page" in p for p in problems), problems)
        finally:
            bad.write_text(text, encoding="utf-8")


class RepositoryTests(unittest.TestCase):
    def test_declarations_are_found_with_their_namespaces(self):
        found = website.lean_lines()
        path, line = found["Semagram.Greedy.A249264.refuted"]
        self.assertEqual(path, "lean/Semagram/Greedy.lean")
        source = (REPO / path).read_text(encoding="utf-8").splitlines()[line - 1]
        self.assertIn("refuted", source)

    def test_every_proof_of_the_library_has_a_line_on_github(self):
        found = website.lean_lines()
        sgs, _ = sgm.load_dir(REPO / "semagrams")
        missing = [n for s in sgs for n in s.lean if n not in found]
        self.assertEqual(missing, [])

    def test_a_statement_breaks_after_each_top_level_and(self):
        self.assertEqual(website.lean_layout("a ∧ (b ∧ c) ∧ d"), "a ∧\n(b ∧ c) ∧\nd")


@unittest.skipUnless(HAVE_LEAN, "Lean is not installed")
class LeanFileTests(unittest.TestCase):
    def test_a_downloaded_lean_file_checks(self):
        lean.build()
        s = sgm.load(REPO / "semagrams" / "gauss-sum.sgm")
        res = lean.check(website.lean_file(website.Entry(s), REPO_URL))
        self.assertEqual([m.text for m in res.errors], [])
        said = [m.text for m in res.messages if m.severity == "information"]
        self.assertEqual(said.count("true"), len(s.checks))


if __name__ == "__main__":
    unittest.main()
