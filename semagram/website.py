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

from . import figure, paths, sgm
from .typeset import plain, prose

ASSETS = Path(__file__).resolve().parent / "website_assets"
LEAN_DIR = paths.CODE / "lean"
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
    entries: list[Entry]
    lean_lines: dict[str, tuple[str, int]]  # Lean name -> (repository path, line)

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


_DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance)\s+([^\s(:{\[]+)"
)


def lean_lines(lean_dir: Path = LEAN_DIR) -> dict[str, tuple[str, int]]:
    """Where each declaration in the Lean library is: full name -> (repository path, line).

    Read as text, tracking `namespace` and `section` blocks, so it needs no Lean."""
    found: dict[str, tuple[str, int]] = {}
    for path in sorted((lean_dir / "Semagram").rglob("*.lean")):
        rel = path.relative_to(lean_dir.parent).as_posix()
        stack: list[tuple[str, str]] = []
        for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), start=1):
            words = line.split()
            if words[:1] == ["namespace"] and len(words) > 1:
                stack.append(("namespace", words[1]))
            elif words[:1] == ["section"]:
                stack.append(("section", words[1] if len(words) > 1 else ""))
            elif words[:1] == ["end"] and stack:
                stack.pop()
            elif m := _DECL.match(line):
                prefix = ".".join(name for kind, name in stack if kind == "namespace")
                full = f"{prefix}.{m.group(1)}" if prefix else m.group(1)
                found.setdefault(full, (rel, number))
    return found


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


def load_site(base_url: str, repo_url: str, root: Path | None = None) -> Site:
    """Every semagram in the library, with its dates and fields."""
    root = root or paths.root()
    sgs, problems = sgm.load_dir(root / "semagrams")
    if problems:
        raise sgm.ParseError(problems)
    dates = git_dates(root)
    entries = []
    for s in sgs:
        first, last = dates.get(f"semagrams/{s.id}.sgm", ("", ""))
        slugs = list(dict.fromkeys(field_slug(f) for f in s.fields if field_slug(f)))
        entries.append(Entry(s, first, last, slugs))
    # Newest first, so a reader sees what changed; the id breaks ties, and orders a build without git.
    entries.sort(key=lambda e: e.id)
    entries.sort(key=lambda e: e.published, reverse=True)
    base = base_url if base_url.endswith("/") else base_url + "/"
    return Site(base, repo_url.rstrip("/"), entries, lean_lines())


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
  <p class="links"><a href="{r}proofs/">Library</a> <a href="{r}fields/">Fields</a>
  <a href="{r}about/">About</a>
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


def entry_row(e: Entry, r: str, heading: str = "h3") -> str:
    """One entry in a list: title, summary and meta, with the data the filter reads."""
    search = " ".join([e.sg.title, e.summary, e.sg.headers["claim"], e.id, *e.fields]).lower()
    fields = ", ".join(field_name(f) for f in e.fields)
    return (
        f'<li class="entry" data-level="{e.level}" data-fields="{" ".join(e.fields)}" '
        f'data-search="{esc(search)}">'
        f'<{heading} class="entry-title"><a href="{r}proofs/{e.id}/">'
        f"{prose(e.sg.title, links=False)}</a></{heading}>"
        f'<p class="entry-summary">{prose(e.summary)}</p>'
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
            out.append(
                f'<section class="group" data-group="{level}"><h2>{LEVELS[level][1]} '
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
  <p class="meta">{seal(e)}<span>{minutes} min read</span>{dates}</p>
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
    where = site.lean_lines.get(name)
    code = f"<code>{esc(name)}</code>"
    if where and site.repo_url:
        return f'<a href="{esc(site.repo_url)}/blob/main/{where[0]}#L{where[1]}">{code}</a>'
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
    lines = [
        f"-- {plain(s.title)}",
        f"-- The claim of semagrams/{s.id}.sgm, checked the way `verify-all` checks it.",
        f"-- In a clone of {repo_url or 'the repository'}, after `python -m semagram lean build`:",
        f"--   cd lean && lake env lean ../{s.id}.lean",
        "-- Lean prints the axioms of each proof, then `true` for each check.",
        "import Semagram",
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
    modules = sorted({site.lean_lines[n][0] for n in e.sg.lean + e.sg.uses if n in site.lean_lines})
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
        "keywords": [field_name(f) for f in e.fields] + e.sg.tags + [LEVELS[e.level][0]],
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


# ---------------------------------------------------------------- the other pages


def home_page(site: Site) -> Page:
    r = up(0)
    checked = [e for e in site.entries if e.checked]
    latest = sorted(site.entries, key=lambda e: (e.published, e.updated, e.id), reverse=True)
    latest = [e for e in latest if e.level == "fact"][:4]
    methods = [e for e in site.entries if e.level == "method"]
    fields = site.field_slugs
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
    body = f"""<div class="home">
<section class="hero">
  <h1>{esc(TAGLINE)}</h1>
  <p class="lede">Semagram is a library of mathematical ideas. Each one is a short page you can read like a
  paper: what it says, the idea that makes it work, a picture, and the argument step by step.
  Underneath, every result is proved in <a class="ext" href="https://lean-lang.org/">Lean</a>, and the
  page tells you exactly what
  was checked.</p>
  <p class="stats"><span><strong>{len(checked)}</strong> checked by Lean</span>
  <span><strong>{len(site.entries)}</strong> entries</span>
  <span><strong>{len(fields)}</strong> fields</span></p>
  <p class="actions"><a class="button" href="{r}proofs/">Browse the library</a>
  <a class="button quiet" href="{r}about/">How it is checked</a></p>
</section>
<section class="latest"><h2>Latest results</h2><ul class="features">{feature}</ul></section>
<section class="how"><h2>How to read a page</h2>
<ol class="anatomy">
  <li><strong>The statement</strong> in a box, as in a paper, with a seal that says whether Lean has
  checked it.</li>
  <li><strong>The key idea</strong>: the one move that makes it work.</li>
  <li><strong>The figure</strong>: the idea as a small graph of objects, pictures and moves. That graph is the
  semagram, and it is also plain text you can download.</li>
  <li><strong>The argument</strong>, step by step. Point at a step and its parts light up in the figure.</li>
  <li><strong>The evidence</strong>: the Lean statement, the proofs, the checks, the sources and who
  proved it first.</li>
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


def library_page(site: Site) -> Page:
    r = up(1)
    level_chips = "".join(
        f'<button type="button" class="pill" data-level="{lv}" aria-pressed="false">{LEVELS[lv][1]}</button>'
        for lv in LEVEL_ORDER
        if any(e.level == lv for e in site.entries)
    )
    field_chips = "".join(
        f'<button type="button" class="pill" data-field="{f}" aria-pressed="false">'
        f"{esc(field_name(f))}</button>"
        for f in site.field_slugs
    )
    body = f"""<div class="listing">
<header class="page-head"><h1>The library</h1>
<p class="dek">Every entry, from single results to general methods. Each is proved in Lean unless its seal
says otherwise.</p></header>
<form class="filters" role="search" hidden>
  <label class="search"><span class="visually-hidden">Search the library</span>
  <input type="search" id="q" placeholder="Search: Fibonacci, induction, squares…" autocomplete="off"></label>
  <div class="pills" aria-label="Kind">{level_chips}</div>
  <div class="pills" aria-label="Field">{field_chips}</div>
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
    updated = max((e.updated for e in entries if e.updated), default=stamp)
    items = []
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
        lines.append(
            f"- [{plain(e.sg.title)}]({url}): {plain(e.summary)} "
            f"({STATUS_TEXT.get(e.sg.status, e.sg.status)}; text: {url}{e.id}.sgm)"
        )
    lines += ["", "## About", "", f"- [How the pages are checked]({site.base_url}about/)"]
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

    pages = [home_page(site), library_page(site), fields_page(site), about_page(site)]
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
