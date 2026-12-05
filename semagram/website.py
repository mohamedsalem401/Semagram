"""The public site: every semagram as a page that reads like a short paper.

`python -m semagram site` writes plain HTML, CSS and one small script into `site/` (git-ignored),
ready for any static host. The design, the pages and the reasons are in docs/site.md. In short:

- an entry's page goes from the summary, the key idea, the figure and the argument down to the
  evidence: the pinned Lean statement, the checks, the sources, downloads and a citation;
- every internal link is relative, so the site works under any path and from disk;
- the site makes no requests to other sites: no web fonts, CDN or analytics.

Dates come from git (first added, last changed), so a build is the same on every machine for
the same commit. `check_links` reads the built pages back and lists every broken internal link.
"""

from __future__ import annotations

import datetime
import html
import json
import re
import shutil
import subprocess
from dataclasses import dataclass, field
from html.parser import HTMLParser
from pathlib import Path

from . import figure, leanscan, news, paths, sgm
from .typeset import plain, prose

ASSETS = Path(__file__).resolve().parent / "website_assets"
SITE_NAME = "Semagram"
TAGLINE = "Mathematics a machine has checked and a person can understand."

LEVELS = {
    "fact": ("Result", "Results", "Theorem"),
    "method": ("Method", "Methods", "Method"),
    "tool": ("Tool", "Tools", "Tool"),
    "theory": ("Theory", "Theories", "Framework"),
}
LEVEL_ORDER = ["fact", "method", "tool", "theory"]
CHECKED = ("proved", "explained")
STATUS_TEXT = {
    "explained": "Checked by Lean · explanation reviewed",
    "proved": "Checked by Lean",
    "stated": "Stated in Lean, not yet proved",
    "tested": "Tested on numbers, not proved",
    "idea": "An idea, not yet tested",
}
# How much a result matters (sgm.IMPORTANCE), as the site names and explains it.
IMPORTANCE_TEXT = {
    "landmark": ("Landmark", "settles a famous problem, one mathematicians outside its field know by name"),
    "major": ("Major", "settles an open problem from the research literature that experts care about"),
    "notable": ("Notable", "settles a conjecture its own source lists as open, such as an OEIS conjecture"),
    "minor": (
        "Minor",
        "progress without a settlement: a reduction, a partial case, or a generalization that is "
        "likely known",
    ),
    "classical": ("Classical", "known mathematics, proved and explained here"),
}
# Proof size: the lines of Lean a proof takes, with every lemma and definition it rests on.
SIZES = (
    (50, "short", "Short proof"),
    (200, "medium", "Medium proof"),
    (1000, "long", "Long proof"),
    (None, "very-long", "Very long proof"),
)
OUTCOME_TEXT = {"proved": "Proved", "disproved": "Disproved", "reduced": "Reduced"}
THINKING_TEXT = {t: t.capitalize() for t in sgm.TAGS}
KIND_WORDS = {
    "object": "object",
    "picture": "picture",
    "claim": "claim",
    "tool": "tool",
    "operation": "operation",
    "quantity": "quantity",
    "example": "example",
    "question": "question",
}


@dataclass
class Entry:
    """A semagram with everything its page needs that the `.sgm` does not hold."""

    sg: sgm.Semagram
    published: str = ""  # the first commit, as a UTC time (2026-12-04T07:17:31Z); "" without git
    updated: str = ""
    fields: list[str] = field(default_factory=list)  # field slugs
    size: int = 0  # lines of Lean, with everything the proof rests on; 0 if it has no proof
    rank: int = 0  # 1 for the top result; 0 for methods, tools and theories, which are not ranked

    @property
    def id(self) -> str:
        return self.sg.id

    @property
    def level(self) -> str:
        return self.sg.level if self.sg.level in LEVELS else "fact"

    @property
    def checked(self) -> bool:
        return self.sg.status in CHECKED

    @property
    def importance(self) -> str:
        return self.sg.importance if self.sg.importance in IMPORTANCE_TEXT else ""

    @property
    def problems(self) -> list[sgm.OpenProblem]:
        return self.sg.open_problems

    @property
    def settled(self) -> list[sgm.OpenProblem]:
        return [p for p in self.problems if p.settled]

    @property
    def size_band(self) -> tuple[str, str]:
        """(slug, label) for the proof's size, or ("", "") when there is no proof to measure."""
        if not (self.checked and self.size):
            return "", ""
        return next((slug, label) for limit, slug, label in SIZES if limit is None or self.size < limit)

    def tags(self) -> list[tuple[str, str, str]]:
        """(facet, slug, label) for every tag the entry shows, most telling first."""
        out = []
        for outcome in sgm.OUTCOMES:
            n = sum(p.outcome == outcome for p in self.problems)
            if n:
                what = "Open problem" if n == 1 else f"{n} open problems"
                out.append(("problem", f"problem-{outcome}", f"{what} {outcome}"))
        if self.importance:
            out.append(("importance", self.importance, IMPORTANCE_TEXT[self.importance][0]))
        slug, label = self.size_band
        if slug:
            out.append(("size", f"size-{slug}", f"{label} · {self.size} lines"))
        out += [("thinking", t, THINKING_TEXT[t]) for t in self.sg.tags if t in THINKING_TEXT]
        return out

    def tag_slugs(self) -> list[str]:
        """What the library's filter matches on: every tag, and `open-problem` for any problem."""
        return (["open-problem"] if self.problems else []) + [slug for _, slug, _ in self.tags()]

    @property
    def summary(self) -> str:
        return self.sg.headers.get("summary") or self.sg.headers["claim"]

    @property
    def insight(self) -> str:
        return self.sg.headers.get("insight", "")

    @property
    def source(self) -> str:
        return self.sg.headers.get("source", "")


@dataclass
class Site:
    base_url: str  # absolute, ending in "/"
    repo_url: str  # https://github.com/<owner>/<repo>, no trailing "/"
    entries: list[Entry]  # in rank order
    lean: dict[str, leanscan.Decl]  # the Lean library, by full name
    news: list[dict] = field(default_factory=list)  # loop/news.json's items, newest first, with an anchor

    def entry(self, entry_id: str) -> Entry | None:
        return next((e for e in self.entries if e.id == entry_id), None)

    def field_entries(self, slug: str) -> list[Entry]:
        return [e for e in self.entries if slug in e.fields]

    @property
    def field_slugs(self) -> list[str]:
        counts: dict[str, int] = {}
        for e in self.entries:
            for f in e.fields:
                counts[f] = counts.get(f, 0) + 1
        return sorted(counts, key=lambda f: (-counts[f], f))

    def problems(self) -> list[tuple[Entry, sgm.OpenProblem]]:
        """Every open problem an entry takes on, settled ones first, in rank order."""
        pairs = [(e, p) for e in self.entries for p in e.problems]
        return sorted(pairs, key=lambda ep: not ep[1].settled)


# ---------------------------------------------------------------- reading the repository


def _utc(seconds: int) -> str:
    return datetime.datetime.fromtimestamp(seconds, datetime.UTC).strftime("%Y-%m-%dT%H:%M:%SZ")


def field_slug(name: str) -> str:
    """`number theory` and `number-theory` are the same field."""
    return re.sub(r"[^a-z0-9]+", "-", name.lower()).strip("-")


def field_name(slug: str) -> str:
    return slug.replace("-", " ").capitalize()


def git_dates(root: Path) -> dict[str, tuple[str, str]]:
    """`semagrams/<file>` -> (first commit, last commit), as UTC times. Empty without git."""
    try:
        out = subprocess.run(
            ["git", "-C", str(root), "log", "--format=@%ct", "--name-only", "--", "semagrams"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=True,
        ).stdout
    except (OSError, subprocess.CalledProcessError):
        return {}
    dates: dict[str, tuple[str, str]] = {}
    current = ""
    for line in out.splitlines():
        if line.startswith("@"):
            current = _utc(int(line[1:]))
        elif line.strip():
            first, last = dates.get(line.strip(), (current, current))
            # git log runs newest first: the last date seen is the first commit.
            dates[line.strip()] = (current, last)
    return dates


def rank_key(e: Entry) -> tuple:
    """The order of the library: importance, then proved before not, then the open problems an
    entry settles and takes on, then the size of its proof. The id breaks ties."""
    tier = list(IMPORTANCE_TEXT).index(e.importance or "classical")
    return (tier, not e.checked, -len(e.settled), -len(e.problems), -e.size, e.id)


def repo_url_from_git(root: Path) -> str:
    """The GitHub address of `origin`, or "" when there is none."""
    try:
        url = subprocess.run(
            ["git", "-C", str(root), "remote", "get-url", "origin"],
            capture_output=True,
            text=True,
            check=True,
        ).stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        return ""
    m = re.match(r"^(?:https://github\.com/|git@github\.com:)([^/]+/[^/]+?)(?:\.git)?/?$", url)
    return f"https://github.com/{m.group(1)}" if m else ""


def load_site(base_url: str, repo_url: str, root: Path | None = None, lean_dir: Path | None = None) -> Site:
    """Every semagram in the library, with its dates, fields and proof size, in rank order."""
    root = root or paths.root()
    sgs, problems = sgm.load_dir(root / "semagrams")
    if problems:
        raise sgm.ParseError(problems)
    dates = git_dates(root)
    lean = leanscan.scan(lean_dir, mathlib_dir=None) if lean_dir else leanscan.scan()
    entries = []
    for s in sgs:
        first, last = dates.get(f"semagrams/{s.id}.sgm", ("", ""))
        slugs = list(dict.fromkeys(field_slug(f) for f in s.fields if field_slug(f)))
        entries.append(Entry(s, first, last, slugs, leanscan.size(lean, s.lean)))
    entries.sort(key=rank_key)
    for number, e in enumerate((e for e in entries if e.level == "fact"), start=1):
        e.rank = number
    base = base_url if base_url.endswith("/") else base_url + "/"
    items = news.load(root)
    items = [{**n, "anchor": a} for n, a in zip(items, news.anchors(items), strict=True)]
    return Site(base, repo_url.rstrip("/"), entries, lean, news.latest(items))


# ---------------------------------------------------------------- the page frame


def esc(text: str) -> str:
    return html.escape(text, quote=True)


def up(depth: int) -> str:
    """The relative path from a page `depth` folders down back to the site's root."""
    return "../" * depth or "./"


def reading_minutes(*texts: str) -> int:
    words = sum(len(t.split()) for t in texts)
    return max(1, round(words / 200))


@dataclass
class Page:
    path: str  # "", "proofs/", "proofs/gauss-sum/": the folder, relative to the root
    title: str  # plain text
    description: str  # plain text
    body: str
    section: str = ""  # the nav item to mark as current
    json_ld: list[dict] = field(default_factory=list)
    og_type: str = "website"

    @property
    def depth(self) -> int:
        return self.path.count("/")


def frame(site: Site, page: Page) -> str:
    """The whole document around a page's body: head, header, footer."""
    r = up(page.depth)
    url = site.base_url + page.path
    title = f"{page.title} · {SITE_NAME}" if page.path else f"{SITE_NAME}: {TAGLINE}"
    description = _clip(page.description, 160)
    ld = "".join(f'<script type="application/ld+json">{_json_script(d)}</script>' for d in page.json_ld)

    def nav(key: str, href: str, label: str) -> str:
        current = ' aria-current="page"' if page.section == key else ""
        return f'<a href="{r}{href}"{current}>{label}</a>'

    source = f'<a href="{esc(site.repo_url)}">Source</a>' if site.repo_url else ""
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{esc(title)}</title>
<meta name="description" content="{esc(description)}">
<link rel="canonical" href="{esc(url)}">
<meta property="og:site_name" content="{SITE_NAME}">
<meta property="og:type" content="{page.og_type}">
<meta property="og:title" content="{esc(page.title)}">
<meta property="og:description" content="{esc(description)}">
<meta property="og:url" content="{esc(url)}">
<meta name="twitter:card" content="summary">
<meta name="color-scheme" content="light dark">
<link rel="icon" href="{r}assets/favicon.svg" type="image/svg+xml">
<link rel="stylesheet" href="{r}assets/site.css">
<link rel="alternate" type="application/atom+xml" title="{SITE_NAME}" href="{r}feed.xml">
<script>document.documentElement.classList.add("js")</script>
<script src="{r}assets/site.js" defer></script>
{ld}
</head>
<body>
<a class="skip" href="#main">Skip to the content</a>
<header class="masthead">
  <a class="brand" href="{r}">{_logo()}<span>{SITE_NAME}</span></a>
  <nav aria-label="Site">
    {nav("library", "proofs/", "Library")}
    {nav("problems", "problems/", "Open problems")}
    {nav("news", "news/", "News")}
    {nav("fields", "fields/", "Fields")}
    {nav("about", "about/", "About")}
    {source}
  </nav>
</header>
<main id="main">
{page.body}
</main>
<footer class="colophon">
  <p><a class="brand small" href="{r}">{_logo()}<span>{SITE_NAME}</span></a> {esc(TAGLINE)}</p>
  <p>Every result marked <em>Checked by Lean</em> is proved in Lean 4 with its standard axioms only,
  and the proof is pinned to the statement on its page.</p>
  <p class="links"><a href="{r}proofs/">Library</a> <a href="{r}problems/">Open problems</a>
  <a href="{r}news/">News</a> <a href="{r}fields/">Fields</a> <a href="{r}about/">About</a>
  <a href="{r}feed.xml">Feed</a> <a href="{r}llms.txt">llms.txt</a> {source}
  <span>Text and code under the MIT licence; quoted sequences keep their own licence.</span></p>
</footer>
</body>
</html>
"""


def _json_script(data: dict) -> str:
    # `</` would end the script element early, whatever the JSON around it says.
    return json.dumps(data, ensure_ascii=False).replace("</", "<\\/")


def _logo() -> str:
    # A ring drawn in one stroke with gaps, after the heptapod logograms the name comes from.
    return (
        '<svg class="logo" viewBox="0 0 32 32" aria-hidden="true"><circle cx="16" cy="16" r="11" '
        'fill="none" stroke="currentColor" stroke-width="3.2" stroke-linecap="round" '
        'stroke-dasharray="44 7 9 9"/><circle cx="16" cy="16" r="2.6" fill="currentColor"/></svg>'
    )


def _clip(text: str, limit: int) -> str:
    text = " ".join(text.split())
    if len(text) <= limit:
        return text
    cut = text[: limit - 1].rsplit(" ", 1)[0]
    return cut.rstrip(",;:") + "…"


# ---------------------------------------------------------------- pieces shared by pages


def seal(e: Entry) -> str:
    cls = "checked" if e.checked else e.sg.status
    mark = "✓ " if e.checked else ""
    return f'<span class="seal {cls}">{mark}{esc(STATUS_TEXT.get(e.sg.status, e.sg.status))}</span>'


def field_links(e: Entry, r: str) -> str:
    return ", ".join(f'<a href="{r}fields/{f}/">{esc(field_name(f))}</a>' for f in e.fields)


def tag_list(e: Entry, r: str) -> str:
    """The entry's tags. Each links to the library, filtered to entries with that tag."""
    items = "".join(
        f'<li><a class="tag {facet}" href="{r}proofs/?tag={slug}" data-tag="{slug}" '
        f'data-facet="{facet}">{esc(label)}</a></li>'
        for facet, slug, label in e.tags()
    )
    return f'<ul class="tags" aria-label="Tags">{items}</ul>' if items else ""


def entry_row(e: Entry, r: str, heading: str = "h3") -> str:
    """One entry in a list: rank, title, summary, tags and meta, with the data the filter reads."""
    words = [e.sg.title, e.summary, e.sg.headers["claim"], e.id, *e.fields]
    search = " ".join(words + [label for _, _, label in e.tags()]).lower()
    fields = ", ".join(field_name(f) for f in e.fields)
    rank = f'<span class="rank" title="Rank among the results">{e.rank}</span>' if e.rank else ""
    return (
        f'<li class="entry{" ranked" if e.rank else ""}" data-level="{e.level}" '
        f'data-fields="{" ".join(e.fields)}" data-tags="{" ".join(e.tag_slugs())}" '
        f'data-size="{e.size}" data-published="{e.published}" data-search="{esc(search)}">{rank}'
        f'<{heading} class="entry-title"><a href="{r}proofs/{e.id}/">'
        f"{prose(e.sg.title, links=False)}</a></{heading}>"
        f'<p class="entry-summary">{prose(e.summary)}</p>{tag_list(e, r)}'
        f'<p class="entry-meta"><span class="level">{LEVELS[e.level][0]}</span>'
        f"<span>{esc(fields)}</span>{seal(e)}</p></li>"
    )


def entry_list(entries: list[Entry], r: str, by_level: bool = True) -> str:
    if not by_level:
        return '<ul class="entries">' + "".join(entry_row(e, r) for e in entries) + "</ul>"
    out = []
    for level in LEVEL_ORDER:
        group = [e for e in entries if e.level == level]
        if group:
            ranked = ', <span class="ranked-note">ranked</span>' if level == "fact" else ""
            out.append(
                f'<section class="group" data-group="{level}"><h2>{LEVELS[level][1]}{ranked} '
                f'<span class="count">{len(group)}</span></h2>'
                f'<ul class="entries">{"".join(entry_row(e, r) for e in group)}</ul></section>'
            )
    return "".join(out)


# ---------------------------------------------------------------- an entry's page


def entry_page(site: Site, e: Entry) -> Page:
    s = e.sg
    r = up(2)
    label = LEVELS[e.level][2] if e.checked else "Conjecture"
    first_field = e.fields[0] if e.fields else ""
    crumb_field = (
        f' <span aria-hidden="true">›</span> '
        f'<a href="{r}fields/{first_field}/">{esc(field_name(first_field))}</a>'
        if first_field
        else ""
    )
    dates = _dates(e)
    rank = (
        f'<a href="{r}proofs/">Ranked {e.rank} of {sum(1 for x in site.entries if x.rank)}</a>'
        if e.rank
        else ""
    )
    minutes = reading_minutes(
        e.summary, e.insight, s.headers["claim"], *(st.text for st in s.steps), e.source
    )

    toc: list[tuple[str, str]] = [("statement", "Statement")]
    parts: list[str] = []
    parts.append(
        f'<section id="statement" class="theorem {"checked" if e.checked else "open"}" '
        'aria-label="Statement">'
        f'<p><span class="theorem-label">{label}.</span> {prose(s.headers["claim"])}</p></section>'
    )
    if e.problems:
        toc.append(("problems", "Open problems"))
        parts.append(_problems_section(e))
    if e.insight:
        toc.append(("idea", "Key idea"))
        parts.append(
            f'<section id="idea" class="insight"><h2>The key idea</h2><p>{prose(e.insight)}</p></section>'
        )
    toc.append(("figure", "Figure"))
    parts.append(_figure_section(s))
    if s.steps:
        toc.append(("argument", "The argument"))
        parts.append(_argument_section(s))
    if s.matches:
        toc.append(("related", "Related"))
        parts.append(_related_section(site, s, r))
    if s.statement:
        toc.append(("lean", "Checked by Lean" if e.checked else "In Lean"))
        parts.append(_lean_section(site, e))
    if e.source or s.refs:
        toc.append(("sources", "Sources and credit"))
        parts.append(_sources_section(e))
    toc.append(("cite", "Downloads and citation"))
    parts.append(_cite_section(site, e))

    toc_html = "".join(f'<li><a href="#{key}">{esc(text)}</a></li>' for key, text in toc)
    body = f"""<div class="article-wrap">
<nav class="toc" aria-label="On this page"><p class="toc-title">On this page</p><ol>{toc_html}</ol></nav>
<article class="paper" data-entry="{esc(e.id)}">
<header class="paper-head">
  <p class="crumbs"><a href="{r}proofs/">Library</a>{crumb_field}</p>
  <p class="kicker"><span class="level">{LEVELS[e.level][0]}</span> <span>{field_links(e, r)}</span></p>
  <h1>{prose(s.title, links=False)}</h1>
  <p class="dek">{prose(e.summary)}</p>
  {tag_list(e, r)}
  <p class="meta">{seal(e)}{rank}<span>{minutes} min read</span>{dates}</p>
</header>
{"".join(parts)}
</article>
</div>"""
    return Page(
        path=f"proofs/{e.id}/",
        title=plain(s.title),
        description=plain(e.summary),
        body=body,
        section="library",
        json_ld=_entry_json_ld(site, e),
        og_type="article",
    )


def _ref_link(e: Entry, key: str) -> str:
    """A citation of the entry's `ref` line, numbered as in its reference list: [2]."""
    keys = [r.key for r in e.sg.refs]
    return f'<a class="cite" href="#ref-{esc(key)}">[{keys.index(key) + 1}]</a>'


def at_source(p: sgm.OpenProblem) -> str:
    state = "Still open at its source" if p.at_source == "open" else "Closed at its source"
    return f'{state} on <time datetime="{p.seen}">{_long_date(p.seen)}</time>'


def _problems_section(e: Entry) -> str:
    items = []
    for p in e.problems:
        other = ""
        if p.after:
            other += f" Settled earlier elsewhere by the same argument: {_ref_link(e, p.after)}."
        if p.also:
            other += (
                f" Settled earlier elsewhere by another route: {_ref_link(e, p.also)}; "
                "this proof is a second one in its own right."
            )
        if p.first_here:
            other = " Settled here first: no earlier solution was found."
        items.append(
            f'<li><span class="outcome {p.outcome}">{OUTCOME_TEXT[p.outcome]}</span> '
            f'<p class="problem-text">{prose(p.text)} {_ref_link(e, p.source)}</p>'
            f'<p class="problem-note">{at_source(p)}.{other}</p></li>'
        )
    lead = "The open problems this entry takes on, and what its Lean proof does to each."
    return (
        f'<section id="problems" class="problems-box"><h2>Open problems</h2><p class="muted">{lead}</p>'
        f'<ul class="problem-list">{"".join(items)}</ul></section>'
    )


def _dates(e: Entry) -> str:
    if not e.published:
        return ""
    added = f'<span>Added <time datetime="{e.published}">{_long_date(e.published[:10])}</time></span>'
    if e.updated and e.updated[:10] != e.published[:10]:
        added += f'<span>Revised <time datetime="{e.updated}">{_long_date(e.updated[:10])}</time></span>'
    return added


def _long_date(iso: str) -> str:
    months = "January February March April May June July August September October November December"
    y, m, d = iso.split("-")
    return f"{int(d)} {months.split()[int(m) - 1]} {y}"


def _figure_section(s: sgm.Semagram) -> str:
    kinds_used = list(dict.fromkeys(n.kind for n in s.nodes))
    legend = "".join(f'<li class="kind-{k}">{KIND_WORDS[k]}</li>' for k in kinds_used)
    nodes = "".join(
        f'<li id="node-{esc(n.id)}" data-node="{esc(n.id)}">'
        f'<span class="chip kind-{n.kind}">{esc(n.id)}</span> '
        f"{prose(n.text)}</li>"
        for n in s.nodes
    )
    edges = "".join(
        f'<li><span class="chip">{esc(e.src)}</span> → <span class="chip">{esc(e.dst)}</span> '
        f"<em>{esc(e.relation.replace('-', ' '))}</em>: {prose(e.why)}</li>"
        for e in s.edges
    )
    edge_block = f"<h3>How they connect</h3><ul class='figure-key edges'>{edges}</ul>" if edges else ""
    drawing = figure.svg(s, f"Figure 1. The idea of {plain(s.title)}, as a graph")
    return f"""<section id="figure" class="figure-section">
<figure class="semagram">
<div class="figure-scroll" tabindex="0">{drawing}</div>
<figcaption><span class="fig-label">Figure 1.</span> The idea as a semagram: the objects and pictures
it uses, and the moves between them. <ul class="legend" aria-label="Kinds of node">{legend}</ul></figcaption>
</figure>
<details class="figure-text"><summary>Read the figure as text</summary>
<h3>The pieces</h3><ul class="figure-key">{nodes}</ul>{edge_block}</details>
</section>"""


def _argument_section(s: sgm.Semagram) -> str:
    kinds = {n.id: n.kind for n in s.nodes}
    items = []
    for i, st in enumerate(s.steps, start=1):
        chips = "".join(
            f'<a class="chip kind-{kinds.get(n, "object")}" href="#node-{esc(n)}" '
            f'data-node="{esc(n)}">{esc(n)}</a>'
            for n in st.nodes
        )
        items.append(
            f'<li id="step-{i}" data-nodes="{esc(" ".join(st.nodes))}"><p>{prose(st.text)}</p>'
            f'<p class="uses" aria-label="Parts of the figure">{chips}</p></li>'
        )
    return f'<section id="argument"><h2>The argument</h2><ol class="steps">{"".join(items)}</ol></section>'


def _related_section(site: Site, s: sgm.Semagram, r: str) -> str:
    cards = []
    for m in s.matches:
        other = site.entry(m.target)
        title = prose(other.sg.title, links=False) if other else esc(m.target)
        kind = LEVELS[other.level][0] if other else ""
        cards.append(
            f'<li><a class="card" href="{r}proofs/{esc(m.target)}/"><span class="relation">'
            f'{esc(m.relation.replace("-", " "))}</span><span class="card-title">{title}</span>'
            f'<span class="card-why">{prose(m.why, links=False)}</span>'
            f'<span class="card-kind">{kind}</span></a></li>'
        )
    return f'<section id="related"><h2>Related</h2><ul class="cards">{"".join(cards)}</ul></section>'


def lean_layout(statement: str) -> str:
    """A long statement, broken after each top-level `∧` so its parts can be read one by one."""
    depth, out, i = 0, [], 0
    while i < len(statement):
        ch = statement[i]
        depth += ch in "([{⟨"
        depth -= ch in ")]}⟩"
        if depth == 0 and statement.startswith(" ∧ ", i):
            out.append(" ∧\n")
            i += 3
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _lean_link(site: Site, name: str) -> str:
    where = site.lean.get(name)
    code = f"<code>{esc(name)}</code>"
    if where and site.repo_url:
        return f'<a href="{esc(site.repo_url)}/blob/main/{where.path}#L{where.line}">{code}</a>'
    return code


def _lean_section(site: Site, e: Entry) -> str:
    s = e.sg
    if e.checked:
        intro = (
            "<p>Lean 4 checks three things about this page, every time the library changes. Each proof "
            "below proves exactly this statement. Nothing rests on more than Lean’s standard axioms. "
            "And each check, which compares the library’s definitions with a direct reading of the claim "
            "on small numbers, evaluates to <code>true</code>.</p>"
        )
    else:
        intro = (
            "<p>The statement is written in Lean, but it is <strong>not proved</strong>. "
            "What supports it so far is in the sources below.</p>"
        )
    proofs = "".join(f"<li>{_lean_link(site, n)}</li>" for n in s.lean)
    uses = "".join(f"<li>{_lean_link(site, n)}</li>" for n in s.uses)
    checks = "".join(
        f'<li><span class="check-name">{esc(c.name)}</span><pre><code>{esc(c.expr)}</code></pre></li>'
        for c in s.checks
    )
    parts = [
        f'<section id="lean" class="evidence"><h2>{"Checked by Lean" if e.checked else "In Lean"}</h2>',
        intro,
        "<h3>The statement</h3>",
        f'<pre class="lean" id="statement-lean"><code>{esc(lean_layout(s.statement))}</code></pre>',
    ]
    if proofs:
        parts.append(f'<h3>{"Proved by" if e.checked else "Named"}</h3><ul class="names">{proofs}</ul>')
    if uses:
        parts.append(
            f"<details><summary>The lemmas it uses ({len(s.uses)})</summary>"
            f'<ul class="names">{uses}</ul></details>'
        )
    if checks:
        parts.append(
            f"<details><summary>The checks that tie it to the words ({len(s.checks)})</summary>"
            f'<ul class="checks">{checks}</ul></details>'
        )
    if e.checked and site.repo_url:
        parts.append(
            "<h3>Check it yourself</h3><p>With Lean installed "
            '(<a class="ext" href="https://lean-lang.org/install/">lean-lang.org</a>):</p>'
            f'<pre class="shell"><code>git clone {esc(site.repo_url)}.git\n'
            f"cd {esc(site.repo_url.rsplit('/', 1)[-1])}\n"
            "python -m semagram lean build\npython -m semagram verify-all</code></pre>"
            "<p>Or, after the build, check this page alone with "
            f'<a href="{esc(e.id)}.lean">{esc(e.id)}.lean</a>: '
            f"<code>cd lean</code>, then <code>lake env lean ../{esc(e.id)}.lean</code>.</p>"
        )
    parts.append("</section>")
    return "".join(parts)


def _sources_section(e: Entry) -> str:
    parts = ['<section id="sources"><h2>Sources and credit</h2>']
    if e.source:
        parts.append(f'<p class="source">{prose(e.source)}</p>')
    if e.sg.refs:
        refs = "".join(f'<li id="ref-{esc(r.key)}">{prose(r.text)}</li>' for r in e.sg.refs)
        parts.append(f'<h3>References</h3><ol class="refs">{refs}</ol>')
    parts.append("</section>")
    return "".join(parts)


def bibtex(site: Site, e: Entry) -> str:
    year = (e.updated or e.published or "")[:4]
    title = plain(e.sg.title).replace("{", "").replace("}", "")
    lines = [
        f"@misc{{semagram-{e.id},",
        f"  title        = {{{title}}},",
        "  author       = {{Semagram}},",
    ]
    if year:
        lines.append(f"  year         = {{{year}}},")
    lines += [
        f"  howpublished = {{\\url{{{site.base_url}proofs/{e.id}/}}}},",
        f"  note         = {{{STATUS_TEXT.get(e.sg.status, e.sg.status)}; source: semagrams/{e.id}.sgm}}",
        "}",
    ]
    return "\n".join(lines) + "\n"


def lean_file(e: Entry, repo_url: str) -> str:
    """A Lean file that checks this entry's claim on its own, as `verify-all` does."""
    s = e.sg
    # A proof that needs Mathlib lives in the side package, lean-mathlib/.
    mathlib = any(n.split(".")[0] == "SemagramMathlib" for n in s.lean)
    folder, library = ("lean-mathlib", "SemagramMathlib") if mathlib else ("lean", "Semagram")
    build = "lake exe cache get && lake build" if mathlib else "python -m semagram lean build"
    lines = [
        f"-- {plain(s.title)}",
        f"-- The claim of semagrams/{s.id}.sgm, checked the way `verify-all` checks it.",
        f"-- In a clone of {repo_url or 'the repository'}, after `{build}` in {folder}/:",
        f"--   cd {folder} && lake env lean ../{s.id}.lean",
        "-- Lean prints the axioms of each proof, then `true` for each check.",
        f"import {library}",
        "",
    ]
    for name in s.lean:
        lines.append(f"example : {s.statement} := @{name}")
    for name in s.lean:
        lines.append(f"#print axioms {name}")
    for c in s.checks:
        lines.append(f"-- check {c.name}")
        lines.append(f"#eval (({c.expr}) : Bool)")
    return "\n".join(lines) + "\n"


def _cite_section(site: Site, e: Entry) -> str:
    modules = sorted({site.lean[n].path for n in e.sg.lean + e.sg.uses if n in site.lean})
    downloads = [
        f'<li><a href="{esc(e.id)}.sgm" download>{esc(e.id)}.sgm</a> '
        "<span>the semagram itself: plain text an LLM can read and write</span></li>"
    ]
    if e.checked:
        downloads.append(
            f'<li><a href="{esc(e.id)}.lean" download>{esc(e.id)}.lean</a> '
            "<span>a Lean file that re-checks the claim, its axioms and its checks</span></li>"
        )
    if site.repo_url:
        downloads += [
            f'<li><a href="{esc(site.repo_url)}/blob/main/{m}">{esc(m)}</a> '
            "<span>the Lean proofs, on GitHub</span></li>"
            for m in modules
        ]
    downloads.append('<li><a href="cite.bib" download>cite.bib</a> <span>a BibTeX entry</span></li>')
    return f"""<section id="cite"><h2>Downloads and citation</h2>
<ul class="downloads">{"".join(downloads)}</ul>
<div class="bib"><button type="button" class="copy" data-copy="#bib-{esc(e.id)}">Copy</button>
<pre id="bib-{esc(e.id)}"><code>{esc(bibtex(site, e))}</code></pre></div>
</section>"""


def _entry_json_ld(site: Site, e: Entry) -> list[dict]:
    url = f"{site.base_url}proofs/{e.id}/"
    org = {"@type": "Organization", "name": SITE_NAME, "url": site.base_url}
    article: dict = {
        "@context": "https://schema.org",
        "@type": "ScholarlyArticle",
        "headline": plain(e.sg.title),
        "abstract": plain(e.summary),
        "about": [field_name(f) for f in e.fields],
        "keywords": [field_name(f) for f in e.fields]
        + [label for facet, _, label in e.tags() if facet != "size"]
        + [LEVELS[e.level][0]],
        "url": url,
        "mainEntityOfPage": url,
        "isAccessibleForFree": True,
        "license": "https://opensource.org/license/mit",
        "author": org,
        "publisher": org,
    }
    if e.published:
        article["datePublished"] = e.published
        article["dateModified"] = e.updated or e.published
    if e.sg.refs:
        article["citation"] = [plain(r.text) for r in e.sg.refs]
    crumbs = {
        "@context": "https://schema.org",
        "@type": "BreadcrumbList",
        "itemListElement": [
            {"@type": "ListItem", "position": 1, "name": "Library", "item": f"{site.base_url}proofs/"},
            {"@type": "ListItem", "position": 2, "name": plain(e.sg.title), "item": url},
        ],
    }
    return [article, crumbs]


# ---------------------------------------------------------------- open problems


def _plural(n: int, one: str, many: str) -> str:
    return one if n == 1 else many


def problem_numbers(site: Site, r: str, more: bool = True) -> str:
    """The open problems in numbers. Lean does the counting: only an entry it has checked may
    carry a `problem` line, so every problem counted as solved has a proof behind it."""
    problems = [p for _, p in site.problems()]
    if not problems:
        return ""
    settled = [p for p in problems if p.settled]
    here = sum(p.first_here for p in settled)
    n = {o: sum(p.outcome == o for p in problems) for o in sgm.OUTCOMES}
    closed = sum(p.at_source == "closed" for p in problems)
    stats = [
        ("lead", len(settled), _plural(len(settled), "open problem solved", "open problems solved")),
        ("", here, "solved here first"),
        ("", n["proved"], "proved"),
        ("", n["disproved"], "disproved"),
        ("", n["reduced"], "reduced, not yet solved"),
        ("", closed, _plural(closed, "closed at its source", "closed at their source")),
    ]
    cells = "".join(
        f'<div class="stat {cls}"><dt>{label}</dt><dd>{count}</dd></div>' for cls, count, label in stats
    )
    seen = max(p.seen for p in problems)
    elsewhere = _credit_note(settled)
    link = f' <a href="{r}problems/">Every open problem, one by one</a>' if more else ""
    return f"""<section class="numbers" aria-labelledby="numbers-title">
<h2 id="numbers-title">Open problems, in numbers</h2>
<dl class="stat-grid">{cells}</dl>
<p class="numbers-note">Each is a conjecture that its own source, an OEIS entry or a paper, lists as open,
and a proof checked by Lean here proves or disproves it. A problem counts as closed only when its
source says so; the sources were read on
<time datetime="{seen}">{_long_date(seen)}</time>.{elsewhere}{link}</p>
</section>"""


def _count_of(n: int, settled: list) -> str:
    return f"All {n}" if n == len(settled) else f"{n} of the {len(settled)}"


def _credit_note(settled: list[sgm.OpenProblem]) -> str:
    """Who settled the solved problems first: here, or someone else by the same argument or by
    another route."""
    if not settled:
        return ""
    here = sum(p.first_here for p in settled)
    same = sum(bool(p.after) for p in settled)
    route = sum(bool(p.also) and not p.after for p in settled)
    if len(settled) == 1:
        if here:
            return " It was solved here first: no earlier solution was found."
        if same:
            return " It was settled earlier elsewhere, by the same argument; the list says by whom."
        return (
            " It was settled earlier elsewhere, by another route, so this proof is a second one in "
            "its own right; the list says by whom."
        )
    parts = []
    if here:
        verb = "was" if here == 1 else "were"
        parts.append(f" {_count_of(here, settled)} {verb} solved here first: no earlier solution was found.")
    if same or route:
        rest = same + route
        verb = "was" if rest == 1 else "were"
        whom = f"{_count_of(rest, settled)} {verb}" if not here else f"The other {rest} {verb}"
        kinds = []
        if same:
            these = _plural(same, "that proof is", "those proofs are")
            kinds.append(f"{same} by the same argument, so {these} not new")
        if route:
            these = _plural(route, "that proof is a second one", "those proofs are second ones")
            kinds.append(f"{route} only by another route, so {these} in their own right")
        parts.append(f" {whom} settled earlier elsewhere: {', and '.join(kinds)}. The list says by whom.")
    return "".join(parts)


def problems_page(site: Site) -> Page:
    r = up(1)
    cards = []
    for e, p in site.problems():
        refs = {ref.key: ref for ref in e.sg.refs}
        verb = "Settled" if p.settled else "Reduced"
        other = ""
        if p.after:
            other += f"<dt>{verb} earlier, by the same argument</dt><dd>{prose(refs[p.after].text)}</dd>"
        if p.also:
            other += f"<dt>{verb} earlier, by another route</dt><dd>{prose(refs[p.also].text)}</dd>"
        if p.first_here:
            other = "<dt>First</dt><dd>Settled here first: no earlier solution was found.</dd>"
        cards.append(
            f'<li class="problem-card"><p class="problem-head"><span class="outcome {p.outcome}">'
            f"{OUTCOME_TEXT[p.outcome]}</span>"
            f'<span class="at-source {p.at_source}">{at_source(p)}</span></p>'
            f'<p class="problem-text">{prose(p.text)}</p><dl class="problem-facts">'
            f"<dt>Posed in</dt><dd>{prose(refs[p.source].text)}</dd>"
            f'<dt>{verb} in</dt><dd><a href="{r}proofs/{e.id}/">{prose(e.sg.title, links=False)}</a> '
            f"{seal(e)}</dd>{other}</dl></li>"
        )
    body = f"""<div class="listing">
<header class="page-head"><h1>Open problems</h1>
<p class="dek">Conjectures that their own source still lists as open, and what Semagram’s Lean proofs do to
them. Lean does the counting: a problem is solved here only when a proof it has checked settles it.</p>
</header>
{problem_numbers(site, r, more=False)}
<section class="counting"><h2>How they are counted</h2><ul>
<li><strong>Solved</strong> means an entry’s Lean proof proves or disproves the conjecture, and
<code>verify-all</code> passes: the proof proves exactly the entry’s pinned statement, with Lean’s standard
axioms only.</li>
<li><strong>Reduced</strong> means the proof turns the problem into a simpler question without settling it.
It does not count as solved.</li>
<li><strong>Closed at its source</strong> means the source itself says so: the OEIS entry, or the paper’s
author. A proof posted anywhere else, here included, does not close a problem.</li>
<li><strong>Solved here first</strong> means no earlier solution was found: not in its source, not on
lefttosolve.com, and not in the published work searched.</li>
<li>When someone settled a problem earlier by the same argument, the problem says who. It still counts
as solved here, because Lean checked this proof, but it is never called new.</li>
<li>When someone settled it earlier by another route, the problem says who, too. The proof here is then
a second proof in its own right: an idea you can see, a short argument and a Lean proof built from
them.</li>
</ul></section>
<section class="problem-section"><h2>The problems <span class="count">{len(cards)}</span></h2>
<ol class="problem-cards">{"".join(cards)}</ol></section>
</div>"""
    settled = sum(p.settled for _, p in site.problems())
    return Page(
        "problems/",
        "Open problems",
        f"{settled} {_plural(settled, 'open problem', 'open problems')} solved in Semagram, each by a "
        "proof Lean has checked, with what the sources say and who settled them first.",
        body,
        "problems",
    )


# ---------------------------------------------------------------- news


def news_href(site: Site, link: str, r: str) -> tuple[str, bool]:
    """Where a news item's link goes on the site, and whether that is outside it: an entry's own
    page, or the file in the repository for what the site does not publish (the atlas, research)."""
    m = news.SGM_RE.match(link)
    if m and site.entry(m["id"]):
        return f"{r}proofs/{m['id']}/", False
    if site.repo_url:
        return f"{site.repo_url}/blob/main/{link}", True
    return "", False


def news_item(site: Site, n: dict, r: str, heading: str = "h3") -> str:
    href, outside = news_href(site, n["link"], r)
    title = prose(n["title"], links=False)
    if href:
        ext = ' class="ext"' if outside else ""
        title = f'<a{ext} href="{esc(href)}">{title}</a>'
    searched = (
        f'<p class="news-searched">Searched for an earlier solution: {prose(n["searched"])}</p>'
        if n.get("searched")
        else ""
    )
    return (
        f'<li class="news-item" id="{n["anchor"]}"><p class="news-head">'
        f'<span class="tier tier-{n["tier"]}">{n["tier"].capitalize()}</span>'
        f'<time datetime="{n["date"]}">{_long_date(n["date"])}</time></p>'
        f'<{heading} class="news-title">{title}</{heading}>'
        f'<p class="news-why">{prose(n["why"])}</p>{searched}</li>'
    )


def news_page(site: Site) -> Page:
    r = up(1)
    days: dict[str, list[dict]] = {}
    for n in site.news:
        days.setdefault(n["date"], []).append(n)
    sections = "".join(
        f'<section class="news-day"><h2 id="day-{day}">{_long_date(day)} '
        f'<span class="count">{len(items)}</span></h2>'
        f'<ol class="news-list">{"".join(news_item(site, n, r) for n in items)}</ol></section>'
        for day, items in days.items()
    )
    tiers = "".join(
        f'<tr><th><span class="tier tier-{t}">{t.capitalize()}</span></th><td>{esc(meaning)}</td>'
        f"<td>{sum(n['tier'] == t for n in site.news)}</td></tr>"
        for t, meaning in news.TIERS.items()
    )
    body = f"""<div class="listing">
<header class="page-head"><h1>News</h1>
<p class="dek">What Semagram has done, newest first: results proved in Lean, hypotheses settled by
measurement, and published mathematics read. The site is rebuilt on every change, so this page is current.
</p></header>
{sections or '<p class="muted">Nothing yet.</p>'}
<section class="counting"><h2>How news is ranked</h2>
<p class="muted">Each item has a tier, and the repository’s own check holds it to the tier’s rule: gold
and above must link a result Lean has passed, and platinum and above must say where an earlier solution
was looked for. Platinum or above means an open problem solved here first.</p>
<table class="tier-table"><thead><tr><th>Tier</th><th>Means</th><th>Items</th></tr></thead>
<tbody>{tiers}</tbody></table></section>
</div>"""
    return Page(
        "news/",
        "News",
        f"What Semagram has done, newest first: {len(site.news)} items, from results proved in Lean to "
        "published mathematics read and measured.",
        body,
        "news",
    )


# ---------------------------------------------------------------- the other pages


def home_page(site: Site) -> Page:
    r = up(0)
    checked = [e for e in site.entries if e.checked]
    latest = sorted(site.entries, key=lambda e: (e.published, e.updated, e.id), reverse=True)
    latest = [e for e in latest if e.level == "fact"][:4]
    methods = [e for e in site.entries if e.level == "method"]
    methods.sort(key=lambda e: e.id)
    fields = site.field_slugs
    n_solved = sum(p.settled for _, p in site.problems())
    n_here = sum(p.first_here for _, p in site.problems())
    solved = (
        f'<a href="{r}problems/"><strong>{n_solved}</strong> '
        f"{_plural(n_solved, 'open problem', 'open problems')} solved</a>"
        if n_solved
        else ""
    )
    if n_here:
        solved += f'<a href="{r}problems/"><strong>{n_here}</strong> solved here first</a>'

    feature = "".join(
        f'<li><a class="feature" href="{r}proofs/{e.id}/">'
        f'<span class="kicker-small">{esc(", ".join(field_name(f) for f in e.fields))}</span>'
        f'<span class="feature-title">{prose(e.sg.title, links=False)}</span>'
        f'<span class="feature-summary">{prose(e.summary, links=False)}</span>'
        f"{seal(e)}</a></li>"
        for e in latest
    )
    method_list = "".join(
        f'<li><a href="{r}proofs/{e.id}/">{prose(e.sg.title, links=False)}</a></li>' for e in methods
    )
    field_chips = "".join(
        f'<li><a class="pill" href="{r}fields/{f}/">{esc(field_name(f))} '
        f"<span>{len(site.field_entries(f))}</span></a></li>"
        for f in fields
    )
    home_news = (
        '<section class="latest-news"><h2>News</h2><ol class="news-list">'
        + "".join(news_item(site, n, r) for n in site.news[:3])
        + f'</ol><p class="more"><a href="{r}news/">All the news</a></p></section>'
        if site.news
        else ""
    )
    body = f"""<div class="home">
<section class="hero">
  <h1>{esc(TAGLINE)}</h1>
  <p class="lede">Semagram is a library of mathematical ideas. Each one is a short page you can read like a
  paper: what it says, the idea that makes it work, a picture, and the argument step by step.
  Underneath, every result is proved in <a class="ext" href="https://lean-lang.org/">Lean</a>, and the
  page tells you exactly what
  was checked.</p>
  <p class="stats">{solved}<span><strong>{len(checked)}</strong> checked by Lean</span>
  <span><strong>{len(site.entries)}</strong> entries</span>
  <span><strong>{len(fields)}</strong> fields</span></p>
  <p class="actions"><a class="button" href="{r}proofs/">Browse the library</a>
  <a class="button quiet" href="{r}about/">How it is checked</a></p>
</section>
{problem_numbers(site, r)}
{home_news}
<section class="latest"><h2>Latest results</h2><ul class="features">{feature}</ul></section>
<section class="how"><h2>How to read a page</h2>
<ol class="anatomy">
  <li><strong>The statement</strong> in a box, as in a paper, with a seal that says whether Lean has
  checked it.</li>
  <li><strong>The key idea</strong>: the one move that makes it work.</li>
  <li><strong>The figure</strong>: the idea as a small graph of objects, pictures and moves. That graph is the
  semagram, and it is also plain text you can download.</li>
  <li><strong>The argument</strong>, step by step. Point at a step and its parts light up in the figure.</li>
  <li><strong>The evidence</strong>: the Lean statement, the proofs, the checks, the sources and
  who else proved it.</li>
</ol></section>
<div class="two-col">
<section><h2>Methods</h2><p class="muted">Ways of proving things, each proved once in general.</p>
<ul class="plain-list">{method_list}</ul></section>
<section><h2>Fields</h2><ul class="pills">{field_chips}</ul></section>
</div>
</div>"""
    ld = {
        "@context": "https://schema.org",
        "@type": "WebSite",
        "name": SITE_NAME,
        "url": site.base_url,
        "description": TAGLINE,
    }
    description = (
        f"{TAGLINE} {len(checked)} results and methods, each proved in Lean and explained step by step."
    )
    return Page("", SITE_NAME, description, body, "", [ld])


def _pill(attrs: str, label: str, count: int) -> str:
    return (
        f'<button type="button" class="pill" {attrs} aria-pressed="false">{esc(label)} '
        f"<span>{count}</span></button>"
    )


def _tag_pills(site: Site, facet: str, slugs_labels: list[tuple[str, str]]) -> str:
    """A pill for each tag of `facet` that some entry has, with its count."""
    out = []
    for slug, label in slugs_labels:
        n = sum(slug in e.tag_slugs() for e in site.entries)
        if n:
            out.append(_pill(f'data-tag="{slug}" data-facet="{facet}"', label, n))
    return "".join(out)


def library_page(site: Site) -> Page:
    r = up(1)
    level_chips = "".join(
        _pill(f'data-level="{lv}"', LEVELS[lv][1], sum(e.level == lv for e in site.entries))
        for lv in LEVEL_ORDER
        if any(e.level == lv for e in site.entries)
    )
    field_chips = "".join(
        _pill(f'data-field="{f}"', field_name(f), len(site.field_entries(f))) for f in site.field_slugs
    )
    quick = _tag_pills(site, "problem", [("open-problem", "Open problems")]) + _tag_pills(
        site, "importance", [(slug, text[0]) for slug, text in IMPORTANCE_TEXT.items()]
    )
    sizes = _tag_pills(site, "size", [(f"size-{slug}", label) for _, slug, label in SIZES])
    thinking = _tag_pills(site, "thinking", list(THINKING_TEXT.items()))
    facets = [("Kind", level_chips), ("Proof size", sizes), ("Thinking", thinking), ("Field", field_chips)]
    facet_html = "".join(
        f'<div class="facet"><p class="facet-name">{name}</p><div class="pills">{pills}</div></div>'
        for name, pills in facets
        if pills
    )
    body = f"""<div class="listing">
<header class="page-head"><h1>The library</h1>
<p class="dek">Every entry, from single results to general methods. Results are ranked: by importance, then
by the open problems they settle, then by the size of their proof. Each is proved in Lean unless its seal
says otherwise.</p></header>
{problem_numbers(site, r)}
<form class="filters" role="search" hidden>
  <div class="filter-top">
  <label class="search"><span class="visually-hidden">Search the library</span>
  <input type="search" id="q" placeholder="Search: Fibonacci, induction, squares…" autocomplete="off"></label>
  <label class="sort"><span>Order</span><select id="sort">
  <option value="rank">Rank</option><option value="new">Newest</option>
  <option value="size">Longest proof</option><option value="az">A to Z</option></select></label>
  </div>
  <div class="pills" aria-label="Importance">{quick}</div>
  <details class="facets"><summary>More filters</summary>{facet_html}</details>
  <p class="filter-status" aria-live="polite"></p>
</form>
{entry_list(site.entries, r)}
<p class="empty" hidden>Nothing matches. Try fewer words, or clear the filters.</p>
</div>"""
    return Page(
        "proofs/",
        "The library",
        f"Every entry in Semagram: {len(site.entries)} results, methods, tools and theories, "
        "each with a figure, its argument and its Lean proof.",
        body,
        "library",
    )


def fields_page(site: Site) -> Page:
    r = up(1)
    cards = []
    for f in site.field_slugs:
        group = site.field_entries(f)
        sample = "".join(f"<li>{prose(e.sg.title, links=False)}</li>" for e in group[:3])
        more = f'<li class="muted">and {len(group) - 3} more</li>' if len(group) > 3 else ""
        cards.append(
            f'<li><a class="field-card" href="{r}fields/{f}/">'
            f'<span class="card-title">{esc(field_name(f))}</span>'
            f'<span class="count">{len(group)} {"entry" if len(group) == 1 else "entries"}</span>'
            f'<ul class="sample">{sample}{more}</ul></a></li>'
        )
    body = f"""<div class="listing">
<header class="page-head"><h1>Fields</h1>
<p class="dek">An entry belongs to every field it draws on. Ideas that cross fields are the ones
Semagram looks for.</p>
</header>
<ul class="field-grid">{"".join(cards)}</ul>
</div>"""
    return Page(
        "fields/",
        "Fields",
        "The fields of mathematics in Semagram, with their results and methods.",
        body,
        "fields",
    )


def field_page(site: Site, slug: str) -> Page:
    r = up(2)
    group = site.field_entries(slug)
    others = sorted({f for e in group for f in e.fields if f != slug})
    also = ", ".join(f'<a href="{r}fields/{f}/">{esc(field_name(f))}</a>' for f in others)
    also_html = f'<p class="muted">Its entries also draw on {also}.</p>' if also else ""
    body = f"""<div class="listing">
<header class="page-head"><p class="crumbs"><a href="{r}fields/">Fields</a></p>
<h1>{esc(field_name(slug))}</h1>
<p class="dek">{len(group)} {"entry" if len(group) == 1 else "entries"} in
{esc(field_name(slug).lower())}.</p>{also_html}
</header>
{entry_list(group, r)}
</div>"""
    return Page(
        f"fields/{slug}/",
        field_name(slug),
        f"Results and methods in {field_name(slug).lower()}, each proved in Lean and explained step by step.",
        body,
        "fields",
    )


def about_page(site: Site) -> Page:
    fragment = (ASSETS / "about.html").read_text(encoding="utf-8")
    fragment = fragment.replace("{{repo}}", esc(site.repo_url or "https://github.com"))
    tiers = "".join(
        f"<tr><th>{label}</th><td>{esc(meaning)}</td>"
        f"<td>{sum(e.importance == slug for e in site.entries)}</td></tr>"
        for slug, (label, meaning) in IMPORTANCE_TEXT.items()
    )
    sizes = []
    low = 0
    for limit, _, label in SIZES:
        span = f"{low} to {limit - 1}" if limit else f"{low} or more"
        sizes.append(f"<tr><th>{label}</th><td>{span} lines</td></tr>")
        low = limit or low
    fragment = fragment.replace("{{importance}}", tiers).replace("{{sizes}}", "".join(sizes))
    return Page(
        "about/",
        "About",
        "How Semagram's pages are made and checked: Lean as the only judge, pinned statements, "
        "and honest credit.",
        f'<article class="paper prose-page">{fragment}</article>',
        "about",
    )


def not_found_page(site: Site) -> str:
    # Served for any missing path, so its links must be absolute.
    page = Page(
        "404.html",
        "Not found",
        "This page does not exist.",
        '<div class="listing"><header class="page-head"><h1>Not found</h1>'
        '<p class="dek">There is no page here. '
        f'Try <a href="{esc(site.base_url)}proofs/">the library</a>.</p></header></div>',
    )
    text = frame(site, page)
    return re.sub(r'(href|src)="(?:\./|(?:\.\./)+)', lambda m: f'{m.group(1)}="{site.base_url}', text)


# ---------------------------------------------------------------- feeds and indexes


def atom(site: Site, today: str) -> str:
    entries = sorted(site.entries, key=lambda e: (e.updated or today, e.id), reverse=True)
    stamp = f"{today}T00:00:00Z"
    days = [f"{n['date']}T00:00:00Z" for n in site.news]
    updated = max([e.updated for e in entries if e.updated] + days, default=stamp)
    items = []
    for n, day in zip(site.news, days, strict=True):
        url = f"{site.base_url}news/#{n['anchor']}"
        items.append(
            "<entry>"
            f"<title>{esc(plain(n['title']))}</title>"
            f'<link href="{esc(url)}"/><id>{esc(url)}</id>'
            f"<published>{day}</published><updated>{day}</updated>"
            f"<summary>{esc(plain(n['why']))}</summary>"
            f'<category term="News"/><category term="{n["tier"].capitalize()}"/>'
            "</entry>"
        )
    for e in entries:
        url = f"{site.base_url}proofs/{e.id}/"
        items.append(
            "<entry>"
            f"<title>{esc(plain(e.sg.title))}</title>"
            f'<link href="{esc(url)}"/><id>{esc(url)}</id>'
            f"<published>{e.published or stamp}</published>"
            f"<updated>{e.updated or stamp}</updated>"
            f"<summary>{esc(plain(e.summary))}</summary>"
            + "".join(f'<category term="{esc(field_name(f))}"/>' for f in e.fields)
            + "</entry>"
        )
    return (
        '<?xml version="1.0" encoding="utf-8"?>\n'
        '<feed xmlns="http://www.w3.org/2005/Atom">'
        f"<title>{SITE_NAME}</title><subtitle>{esc(TAGLINE)}</subtitle>"
        f'<link href="{esc(site.base_url)}"/><link rel="self" href="{esc(site.base_url)}feed.xml"/>'
        f"<id>{esc(site.base_url)}</id><updated>{updated}</updated>"
        f"<author><name>{SITE_NAME}</name></author>" + "".join(items) + "</feed>\n"
    )


def sitemap(site: Site, pages: list[Page]) -> str:
    dated = {f"proofs/{e.id}/": e.updated for e in site.entries if e.updated}
    urls = "".join(
        f"<url><loc>{esc(site.base_url + p.path)}</loc>"
        + (f"<lastmod>{dated[p.path]}</lastmod>" if p.path in dated else "")
        + "</url>"
        for p in pages
    )
    return (
        '<?xml version="1.0" encoding="utf-8"?>\n'
        f'<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">{urls}</urlset>\n'
    )


def llms_txt(site: Site) -> str:
    lines = [
        f"# {SITE_NAME}",
        "",
        f"> {TAGLINE} Each entry is a semagram: one idea as a small graph in plain text (`.sgm`), "
        "with a claim, steps, and the Lean names that prove it.",
        "",
        "## Entries",
        "",
    ]
    for e in site.entries:
        url = f"{site.base_url}proofs/{e.id}/"
        rank = f"rank {e.rank}; " if e.rank else ""
        importance = f"{IMPORTANCE_TEXT[e.importance][0].lower()}; " if e.importance else ""
        lines.append(
            f"- [{plain(e.sg.title)}]({url}): {plain(e.summary)} "
            f"({rank}{importance}{STATUS_TEXT.get(e.sg.status, e.sg.status)}; text: {url}{e.id}.sgm)"
        )
    lines += [
        "",
        "## About",
        "",
        f"- [Open problems, and how they are counted]({site.base_url}problems/)",
        f"- [News, newest first]({site.base_url}news/)",
        f"- [How the pages are checked and ranked]({site.base_url}about/)",
    ]
    if site.repo_url:
        lines.append(f"- [Source]({site.repo_url})")
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------- building


def build(out: Path, base_url: str, repo_url: str, today: str, root: Path | None = None) -> list[Path]:
    """Write the whole site into `out`, replacing what was there. Returns the files written."""
    site = load_site(base_url, repo_url, root)
    root = root or paths.root()
    if out.exists():
        shutil.rmtree(out)
    written: list[Path] = []

    def write(rel: str, text: str) -> None:
        target = out / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text, encoding="utf-8", newline="\n")
        written.append(target)

    pages = [home_page(site), library_page(site), problems_page(site), news_page(site), fields_page(site)]
    pages.append(about_page(site))
    pages += [field_page(site, f) for f in site.field_slugs]
    pages += [entry_page(site, e) for e in site.entries]
    for page in pages:
        write(page.path + "index.html", frame(site, page))
    for e in site.entries:
        sgm_path = root / "semagrams" / f"{e.id}.sgm"
        write(f"proofs/{e.id}/{e.id}.sgm", sgm_path.read_text(encoding="utf-8"))
        write(f"proofs/{e.id}/cite.bib", bibtex(site, e))
        if e.checked:
            write(f"proofs/{e.id}/{e.id}.lean", lean_file(e, site.repo_url))
    write("404.html", not_found_page(site))
    write("feed.xml", atom(site, today))
    write("sitemap.xml", sitemap(site, pages))
    write("robots.txt", f"User-agent: *\nAllow: /\n\nSitemap: {site.base_url}sitemap.xml\n")
    write("llms.txt", llms_txt(site))
    for asset in ("site.css", "site.js", "favicon.svg"):
        write(f"assets/{asset}", (ASSETS / asset).read_text(encoding="utf-8"))
    # GitHub Pages would otherwise run Jekyll, which skips nothing here but slows every deploy.
    write(".nojekyll", "")
    return written


class _Links(HTMLParser):
    def __init__(self) -> None:
        super().__init__()
        self.links: list[str] = []
        self.ids: set[str] = set()

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        for key, value in attrs:
            if key in ("href", "src") and value:
                self.links.append(value)
            if key == "id" and value:
                self.ids.add(value)


def check_links(out: Path) -> list[str]:
    """Every internal link in the built site that points at nothing, as `page: link`."""
    problems = []
    pages = sorted(out.rglob("*.html"))
    parsed = {}
    for page in pages:
        p = _Links()
        p.feed(page.read_text(encoding="utf-8"))
        parsed[page.resolve()] = p
    for page, p in parsed.items():
        if page.name == "404.html":
            continue  # its links are absolute, to the live site
        for link in p.links:
            if re.match(r"^[a-z][a-z0-9+.-]*:", link) or link.startswith("//"):
                continue
            target, _, fragment = link.partition("#")
            if not target:
                if fragment and fragment not in p.ids:
                    problems.append(
                        f"{page.relative_to(out.resolve()).as_posix()}: #{fragment} is not on the page"
                    )
                continue
            dest = (page.parent / target.split("?")[0]).resolve()
            if target.endswith("/") or dest.is_dir():
                dest = dest / "index.html"
            if not dest.exists():
                problems.append(f"{page.relative_to(out.resolve()).as_posix()}: {link} points at nothing")
            elif fragment and dest.suffix == ".html":
                other = parsed.get(dest)
                if other is not None and fragment not in other.ids:
                    problems.append(
                        f"{page.relative_to(out.resolve()).as_posix()}: {link}: no #{fragment} there"
                    )
    return problems
