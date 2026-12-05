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
importance: notable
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
ref prior : Someone else, first, https://example.org/prior
problem proved oeis open 2026-12-04 after prior : The doubling conjecture in A005843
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

NEWS = {
    "news": [
        {
            "date": "2026-12-04",
            "tier": "notable",
            "title": "A tool for <b>counting</b>",
            "link": "atlas/README.md",
            "why": "It counts.",
        },
        {
            "date": "2026-12-04",
            "tier": "silver",
            "title": "Read the atlas",
            "link": "atlas/README.md",
            "why": "H1, supported.",
        },
        {
            "date": "2026-12-03",
            "tier": "gold",
            "title": "The doubling conjecture, proved",
            "link": "semagrams/doubling.sgm",
            "why": "Someone else was first.",
        },
    ]
}


class SiteTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root = Path(tempfile.mkdtemp(prefix="semagram-site-"))
        (cls.root / "semagrams").mkdir()
        (cls.root / "semagrams" / "doubling.sgm").write_text(PROVED, encoding="utf-8")
        (cls.root / "semagrams" / "halving.sgm").write_text(TESTED, encoding="utf-8")
        (cls.root / "loop").mkdir()
        (cls.root / "loop" / "news.json").write_text(json.dumps(NEWS), encoding="utf-8")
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
            "problems/index.html",
            "news/index.html",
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

    def test_results_are_ranked_and_tagged(self):
        listing = self.page("proofs/index.html")
        row = re.search(r'<li class="entry ranked".*?</p></li>', listing, re.S).group(0)
        self.assertIn('data-tags="open-problem problem-proved notable size-', row)
        self.assertIn('<span class="rank" title="Rank among the results">1</span>', row)
        for label in ["Open problem proved", "Notable", "Algebraic"]:
            self.assertIn(f">{label}</a>", row)
        self.assertIn('href="../proofs/?tag=notable"', row)
        halving = re.search(r'<li class="entry" data-level="method".*?</p></li>', listing, re.S).group(0)
        self.assertNotIn('class="rank"', halving)  # methods are not ranked
        self.assertIn("Ranked 1 of 1", self.page("proofs/doubling/index.html"))

    def test_open_problems_are_counted_by_lean_and_credited(self):
        problems = self.page("problems/index.html")
        self.assertIn('<div class="stat lead"><dt>open problem solved</dt><dd>1</dd></div>', problems)
        self.assertIn("<dt>closed at their source</dt><dd>0</dd>", problems)
        self.assertIn("It was settled earlier elsewhere, by the same argument", problems)
        self.assertIn("<dt>solved here first</dt><dd>0</dd>", problems)
        self.assertIn("The doubling conjecture", problems)
        self.assertIn('href="https://example.org/prior"', problems)  # who settled it first
        self.assertIn("Still open at its source on", problems)
        self.assertIn(
            '<a href="./problems/"><strong>1</strong> open problem solved</a>', self.page("index.html")
        )
        entry = self.page("proofs/doubling/index.html")
        self.assertIn('id="problems"', entry)
        self.assertIn('by the same argument: <a class="cite" href="#ref-prior">[2]</a>', entry)

    def test_a_proof_by_another_route_is_a_second_proof_not_a_later_one(self):
        root = Path(tempfile.mkdtemp(prefix="semagram-site-"))
        self.addCleanup(shutil.rmtree, root, ignore_errors=True)
        (root / "semagrams").mkdir()
        text = PROVED.replace("after prior", "also prior")
        (root / "semagrams" / "doubling.sgm").write_text(text, encoding="utf-8")
        (root / "semagrams" / "halving.sgm").write_text(TESTED, encoding="utf-8")
        website.build(root / "site", BASE, REPO_URL, "2026-12-04", root=root)
        problems = (root / "site" / "problems" / "index.html").read_text(encoding="utf-8")
        entry = (root / "site" / "proofs" / "doubling" / "index.html").read_text(encoding="utf-8")
        self.assertIn(
            "It was settled earlier elsewhere, by another route, so this proof is a second one", problems
        )
        self.assertIn("<dt>Settled earlier, by another route</dt>", problems)
        self.assertIn(
            'another route: <a class="cite" href="#ref-prior">[2]</a>; this proof is a second one', entry
        )
        for page in (problems, entry):
            self.assertNotIn("by the same argument</dt>", page)
            self.assertNotIn("elsewhere by the same argument:", page)
            self.assertNotIn("solved here first: no earlier", page)

    def _build_with(self, text: str) -> Path:
        root = Path(tempfile.mkdtemp(prefix="semagram-site-"))
        self.addCleanup(shutil.rmtree, root, ignore_errors=True)
        (root / "semagrams").mkdir()
        (root / "semagrams" / "doubling.sgm").write_text(text, encoding="utf-8")
        (root / "semagrams" / "halving.sgm").write_text(TESTED, encoding="utf-8")
        website.build(root / "site", BASE, REPO_URL, "2026-12-04", root=root)
        return root / "site"

    def test_a_problem_no_one_settled_before_is_solved_here_first(self):
        site = self._build_with(PROVED.replace(" after prior", ""))
        problems = (site / "problems" / "index.html").read_text(encoding="utf-8")
        entry = (site / "proofs" / "doubling" / "index.html").read_text(encoding="utf-8")
        home = (site / "index.html").read_text(encoding="utf-8")
        self.assertIn("<dt>solved here first</dt><dd>1</dd>", problems)
        self.assertIn("It was solved here first: no earlier solution was found.", problems)
        self.assertIn("<dt>First</dt>", problems)
        self.assertIn("Settled here first: no earlier solution was found.", entry)
        self.assertIn("<strong>1</strong> solved here first</a>", home)
        self.assertNotIn("earlier elsewhere", problems + entry)

    def test_a_problem_settled_before_both_ways_names_both(self):
        site = self._build_with(PROVED.replace("after prior", "after prior also oeis"))
        problems = (site / "problems" / "index.html").read_text(encoding="utf-8")
        self.assertIn("<dt>Settled earlier, by the same argument</dt>", problems)
        self.assertIn("<dt>Settled earlier, by another route</dt>", problems)
        self.assertIn("It was settled earlier elsewhere, by the same argument", problems)
        self.assertIn("<dt>solved here first</dt><dd>0</dd>", problems)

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
        ids = [
            e.findtext("{http://www.w3.org/2005/Atom}id")
            for e in feed.iter("{http://www.w3.org/2005/Atom}entry")
        ]
        self.assertEqual(len(ids), 5)  # two entries and three news items
        self.assertIn(f"{BASE}news/#2026-12-04-read-the-atlas", ids)
        urls = ET.fromstring(self.page("sitemap.xml"))
        self.assertIn(f"{BASE}proofs/doubling/", [u[0].text for u in urls])
        self.assertIn("proofs/doubling/doubling.sgm", self.page("llms.txt"))
        self.assertIn(f"{BASE}problems/", [u[0].text for u in urls])

    def test_news_lists_updates_newest_first_each_linked_to_its_output(self):
        html = self.page("news/index.html")
        # The newer day first; within a day the higher tier first.
        self.assertLess(html.index("Read the atlas"), html.index("A tool for"))
        self.assertLess(html.index("A tool for"), html.index("The doubling conjecture"))
        self.assertIn('id="2026-12-04-read-the-atlas"', html)
        self.assertIn('href="../proofs/doubling/">The doubling conjecture', html)
        self.assertIn(f'class="ext" href="{REPO_URL}/blob/main/atlas/README.md"', html)
        self.assertNotIn("<b>counting", html)  # escaped
        self.assertIn('aria-current="page">News', html)
        home = self.page("index.html")
        self.assertIn('<a href="./news/">All the news</a>', home)
        self.assertIn("Read the atlas", home)
        self.assertIn(f"{BASE}news/", self.page("llms.txt"))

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

    def test_a_mathlib_proofs_lean_file_imports_the_side_package(self):
        text = website.lean_file(website.Entry(sgm.load(REPO / "semagrams" / "a084068.sgm")), REPO_URL)
        self.assertIn("\nimport SemagramMathlib\n", text)
        self.assertIn("cd lean-mathlib && lake env lean ../a084068.lean", text)
        self.assertNotIn("import Semagram\n", text)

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


class RankTests(unittest.TestCase):
    def entry(self, text: str, size: int = 0) -> website.Entry:
        return website.Entry(sgm.parse(text), size=size)

    def test_importance_comes_first_then_problems_then_size(self):
        notable = self.entry(PROVED, size=5)
        classical_big = self.entry(PROVED.replace("importance: notable", "importance: classical"), size=900)
        classical_big.sg.open_problems.clear()
        classical_small = self.entry(PROVED.replace("importance: notable", "importance: classical"), size=10)
        classical_small.sg.open_problems.clear()
        ordered = sorted([classical_small, classical_big, notable], key=website.rank_key)
        self.assertEqual([e.size for e in ordered], [5, 900, 10])

    def test_size_bands_leave_room_for_really_big_proofs(self):
        e = self.entry(PROVED)
        for lines, band in [(12, "short"), (50, "medium"), (436, "long"), (1000, "very-long")]:
            e.size = lines
            self.assertEqual(e.size_band[0], band)
        e.size = 0
        self.assertEqual(e.size_band, ("", ""))


class RepositoryTests(unittest.TestCase):
    def test_the_library_ranks_its_open_problems_first(self):
        site = website.load_site(BASE, REPO_URL, REPO)
        top = [e for e in site.entries if e.rank][:4]
        self.assertTrue(all(e.importance == "notable" and e.settled for e in top), [e.id for e in top])
        self.assertEqual([e.rank for e in top], [1, 2, 3, 4])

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

    @unittest.skipUnless(
        (lean.MATHLIB_PROJECT / ".lake" / "packages" / "mathlib").is_dir(), "lean-mathlib has no Mathlib yet"
    )
    def test_a_downloaded_mathlib_lean_file_checks(self):
        lean.build(project=lean.MATHLIB_PROJECT)
        s = sgm.load(REPO / "semagrams" / "a084068.sgm")
        res = lean.check(website.lean_file(website.Entry(s), REPO_URL), project=lean.MATHLIB_PROJECT)
        self.assertEqual([m.text for m in res.errors], [])
        said = [m.text for m in res.messages if m.severity == "information"]
        self.assertEqual(said.count("true"), len(s.checks))


if __name__ == "__main__":
    unittest.main()
