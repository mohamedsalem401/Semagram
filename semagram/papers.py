"""Papers to tools: which methods arXiv's mathematics papers name, field by field.

The atlas (`atlas.py`) counts the tools that Mathlib's proofs use. This module counts the tools
that papers *name* in their titles and abstracts, so the two can be set side by side. The
metadata is harvested from arXiv's OAI-PMH service (`oaipmh.arxiv.org`), one page of about 1,300
records every few seconds, and cached gzipped in `.semagram/corpus/arxiv/` (git-ignored).

What is published is counts, shares and arXiv identifiers only. Abstracts are read to count
words in them and are never copied out: many are licensed to arXiv for distribution alone.

A paper's field is its primary arXiv category (`math.NT` is number theory). A tool is a phrase
from `TOOLS`, each tagged like the semagrams (visual, algebraic, combinatorial, analytic,
logical, computational). A phrase is a coarse sign: "induction" in an abstract usually means
a proof by induction, and sometimes does not. The numbers are read as rough shares, not as facts
about any one paper.
"""

from __future__ import annotations

import gzip
import json
import math
import os
import re
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from collections import Counter, defaultdict
from collections.abc import Callable, Iterator
from pathlib import Path

from . import paths

OAI = "https://oaipmh.arxiv.org/oai"
USER_AGENT = "semagram-research/0.1 (+https://github.com/mohamedsalem401/Semagram)"
NS = {"oai": "http://www.openarchives.org/OAI/2.0/", "ax": "http://arxiv.org/OAI/arXiv/"}

FIELDS = {
    "math.AC": ("Commutative Algebra", "RingTheory"),
    "math.AG": ("Algebraic Geometry", "AlgebraicGeometry"),
    "math.AP": ("Analysis of PDEs", "Analysis"),
    "math.AT": ("Algebraic Topology", "AlgebraicTopology"),
    "math.CA": ("Classical Analysis and ODEs", "Analysis"),
    "math.CO": ("Combinatorics", "Combinatorics"),
    "math.CT": ("Category Theory", "CategoryTheory"),
    "math.CV": ("Complex Variables", "Analysis"),
    "math.DG": ("Differential Geometry", "Geometry"),
    "math.DS": ("Dynamical Systems", "Dynamics"),
    "math.FA": ("Functional Analysis", "Analysis"),
    "math.GM": ("General Mathematics", ""),
    "math.GN": ("General Topology", "Topology"),
    "math.GR": ("Group Theory", "GroupTheory"),
    "math.GT": ("Geometric Topology", "Topology"),
    "math.HO": ("History and Overview", ""),
    "math.IT": ("Information Theory", "InformationTheory"),
    "math.KT": ("K-Theory and Homology", "AlgebraicTopology"),
    "math.LO": ("Logic", "Logic"),
    "math.MG": ("Metric Geometry", "Geometry"),
    "math.MP": ("Mathematical Physics", ""),
    "math.NA": ("Numerical Analysis", ""),
    "math.NT": ("Number Theory", "NumberTheory"),
    "math.OA": ("Operator Algebras", "Analysis"),
    "math.OC": ("Optimization and Control", ""),
    "math.PR": ("Probability", "Probability"),
    "math.QA": ("Quantum Algebra", ""),
    "math.RA": ("Rings and Algebras", "Algebra"),
    "math.RT": ("Representation Theory", "RepresentationTheory"),
    "math.SG": ("Symplectic Geometry", "Geometry"),
    "math.SP": ("Spectral Theory", "Analysis"),
    "math.ST": ("Statistics Theory", "Probability"),
}

# (tool, tag, pattern). Patterns are matched case-insensitively on the title and abstract.
TOOLS: list[tuple[str, str, str]] = [
    ("induction", "logical", r"\binduction\b|\binductive(?:ly)? (?:argument|proof)"),
    ("contradiction", "logical", r"\bcontradiction\b"),
    ("compactness argument", "logical", r"\bcompactness (?:argument|theorem)"),
    ("forcing", "logical", r"\bforcing\b"),
    ("ultraproducts", "logical", r"\bultraproduct"),
    ("model theory", "logical", r"\bmodel[- ]theor"),
    ("Zorn's lemma or choice", "logical", r"\bzorn|\baxiom of choice"),
    ("diagonal argument", "logical", r"\bdiagonal(?:ization)? argument|\bdiagonali[sz]ation\b"),
    ("pigeonhole", "combinatorial", r"\bpigeonhole"),
    ("double counting", "combinatorial", r"\bdouble counting|\bcounting in two ways"),
    ("probabilistic method", "combinatorial", r"\bprobabilistic method|\brandom construction"),
    ("generating functions", "combinatorial", r"\bgenerating function"),
    ("bijections", "combinatorial", r"\bbijecti(?:on|ve proof)"),
    ("regularity lemma", "combinatorial", r"\bregularity lemma"),
    ("Ramsey theory", "combinatorial", r"\bramsey"),
    ("inclusion-exclusion", "combinatorial", r"\binclusion[- ]exclusion"),
    ("polynomial method", "combinatorial", r"\bpolynomial method|\bcombinatorial nullstellensatz"),
    ("container method", "combinatorial", r"\bcontainer (?:method|lemma)|\bhypergraph containers"),
    ("local lemma", "combinatorial", r"\blocal lemma"),
    ("sieve methods", "combinatorial", r"\bsieve"),
    ("spectral sequences", "algebraic", r"\bspectral sequence"),
    ("cohomology", "algebraic", r"\bcohomolog"),
    ("sheaves", "algebraic", r"\bshea(?:f|ves)\b"),
    ("Galois theory", "algebraic", r"\bgalois"),
    ("Groebner bases", "algebraic", r"\bgr(?:ö|o|oe)bner"),
    ("Lie algebras", "algebraic", r"\blie algebra"),
    ("derived categories", "algebraic", r"\bderived categor|\bhomological algebra"),
    ("K-theory", "algebraic", r"\bk-theor"),
    ("Hopf algebras", "algebraic", r"\bhopf algebra"),
    ("group actions", "algebraic", r"\bgroup action|\bacts? (?:freely|transitively|properly)"),
    ("quadratic forms", "algebraic", r"\bquadratic form"),
    ("modular forms", "algebraic", r"\bmodular form"),
    ("tensor methods", "algebraic", r"\btensor product|\btensor categor"),
    ("Fourier analysis", "analytic", r"\bfourier"),
    ("harmonic analysis", "analytic", r"\bharmonic analysis"),
    ("Sobolev spaces", "analytic", r"\bsobolev"),
    ("variational methods", "analytic", r"\bvariational"),
    ("fixed point theorems", "analytic", r"\bfixed[- ]point theorem"),
    ("maximum principle", "analytic", r"\bmaximum principle"),
    ("a priori estimates", "analytic", r"\ba priori estimate|\benergy estimate"),
    ("inequalities", "analytic", r"\bcauchy[- ]schwarz|\bh(?:ö|o)lder(?:'s)? inequality|\bjensen"),
    ("complex analysis", "analytic", r"\bcontour integra|\bresidue theorem|\bholomorphic"),
    ("saddle point method", "analytic", r"\bsaddle[- ]point method|\bsteepest descent"),
    ("martingales", "analytic", r"\bmartingale"),
    ("concentration inequalities", "analytic", r"\bconcentration inequalit|\bconcentration of measure"),
    ("large deviations", "analytic", r"\blarge deviation"),
    ("ergodic theory", "analytic", r"\bergodic"),
    ("Lyapunov functions", "analytic", r"\blyapunov"),
    ("Hilbert and Banach spaces", "analytic", r"\bhilbert space|\bbanach space"),
    ("Morse theory", "visual", r"\bmorse theor|\bmorse function"),
    ("geodesics", "visual", r"\bgeodesic"),
    ("curvature", "visual", r"\bcurvature"),
    ("convexity", "visual", r"\bconvex"),
    ("polytopes", "visual", r"\bpolytope"),
    ("tilings", "visual", r"\btiling"),
    ("triangulations", "visual", r"\btriangulation"),
    ("diagrams", "visual", r"\bdiagram"),
    ("moduli spaces", "visual", r"\bmoduli space"),
    ("Ricci flow", "visual", r"\bricci flow"),
    ("computer-assisted proof", "computational", r"\bcomputer[- ]assisted|\bcomputer[- ]aided proof"),
    ("algorithms", "computational", r"\balgorithm"),
    ("numerical experiments", "computational", r"\bnumerical (?:experiment|simulation|evidence)"),
    ("Monte Carlo", "computational", r"\bmonte carlo"),
    ("SAT solvers", "computational", r"\bsat solver|\bsatisfiability solver"),
    (
        "formal proof",
        "computational",
        r"\bformali[sz]ed\b|\bformali[sz]ation\b|\blean 4\b|\bmathlib\b|\bcoq\b|\bisabelle",
    ),
    ("exhaustive search", "computational", r"\bexhaustive (?:computer )?search|\bbrute[- ]force"),
    ("machine learning", "computational", r"\bmachine learning|\bneural network|\blarge language model"),
]
TOOL_RES = [(name, tag, re.compile(pat, re.I)) for name, tag, pat in TOOLS]


# --- harvesting --------------------------------------------------------------------------------


def folder(set_spec: str, since: str) -> Path:
    return paths.state() / "corpus" / "arxiv" / f"{set_spec}-from-{since}"


def _get(url: str) -> bytes:
    """One OAI-PMH request, waiting as long as arXiv asks when it answers 503."""
    for _ in range(8):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
            with urllib.request.urlopen(req, timeout=300) as r:
                return r.read()
        except urllib.error.HTTPError as e:
            if e.code != 503:
                raise
            time.sleep(min(int(e.headers.get("Retry-After") or 30), 300))
    raise RuntimeError(f"arXiv kept answering 503 for {url}")


TOKEN_RE = re.compile(r"<resumptionToken[^>]*>([^<]*)</resumptionToken>")


def harvest(
    set_spec: str = "math",
    since: str = "2024-12-01",
    pause: float = 5.0,
    opener: Callable[[str], bytes] = _get,
    out: Path | None = None,
    max_pages: int | None = None,
) -> int:
    """Download every record of `set_spec` changed since `since`; resumes where it stopped.

    Pages are saved as `page-00001.xml.gz`, and `next.txt` keeps the resumption token, or `done`.
    Returns the number of pages cached.
    """
    out = out or folder(set_spec, since)
    out.mkdir(parents=True, exist_ok=True)
    state = out / "next.txt"
    pages = len(list(out.glob("page-*.xml.gz")))
    token = state.read_text(encoding="utf-8").strip() if state.exists() else None
    fetched = 0
    while token != "done" and (max_pages is None or fetched < max_pages):
        if token:
            url = f"{OAI}?verb=ListRecords&resumptionToken={urllib.parse.quote(token, safe='')}"
        else:
            query = {"verb": "ListRecords", "metadataPrefix": "arXiv", "set": set_spec, "from": since}
            url = f"{OAI}?{urllib.parse.urlencode(query)}"
        body = opener(url)
        pages += 1
        tmp = out / f"page-{pages:05d}.tmp"
        with gzip.open(tmp, "wb") as f:
            f.write(body)
        os.replace(tmp, out / f"page-{pages:05d}.xml.gz")
        m = TOKEN_RE.search(body.decode("utf-8", errors="replace"))
        token = urllib.parse.unquote(m.group(1)).strip() if m and m.group(1).strip() else "done"
        paths.write_atomic(state, token + "\n")
        fetched += 1
        if token != "done":
            time.sleep(pause)
    return pages


def parse_page(xml: bytes | str) -> list[dict]:
    """The records of one OAI-PMH page: id, title, abstract, categories, MSC classes, created."""
    root = ET.fromstring(xml)
    out = []
    for rec in root.iter(f"{{{NS['oai']}}}record"):
        meta = rec.find("oai:metadata/ax:arXiv", NS)
        if meta is None:
            continue  # a deleted record has a header only

        def text(tag: str, meta: ET.Element = meta) -> str:
            el = meta.find(f"ax:{tag}", NS)
            return " ".join((el.text or "").split()) if el is not None else ""

        out.append(
            {
                "id": text("id"),
                "title": text("title"),
                "abstract": text("abstract"),
                "categories": text("categories").split(),
                "msc": text("msc-class"),
                "created": text("created"),
            }
        )
    return out


def records(out: Path) -> Iterator[dict]:
    """Every cached record once, newest version first wins."""
    seen: set[str] = set()
    for page in sorted(out.glob("page-*.xml.gz"), reverse=True):
        with gzip.open(page, "rb") as f:
            for r in parse_page(f.read()):
                if r["id"] and r["id"] not in seen:
                    seen.add(r["id"])
                    yield r


# --- counting ----------------------------------------------------------------------------------


def tools_in(text: str) -> list[str]:
    return [name for name, _, rx in TOOL_RES if rx.search(text)]


def build(recs: Iterator[dict] | list[dict]) -> dict:
    """Per field: papers, cross-listing, tools named and their lift; per tool: how far it travels."""
    by_field: Counter = Counter()
    crossed: Counter = Counter()  # papers whose categories reach another field
    tool_field: dict[str, Counter] = defaultdict(Counter)
    tool_total: Counter = Counter()
    examples: dict[str, list[str]] = defaultdict(list)
    pairs: Counter = Counter()
    total = 0
    for r in recs:
        cats = [c for c in r["categories"] if c in FIELDS]
        if not r["categories"] or r["categories"][0] not in FIELDS:
            continue  # only papers whose primary category is mathematics
        primary = r["categories"][0]
        total += 1
        by_field[primary] += 1
        others = {c for c in r["categories"][1:] if c != primary}
        if others:
            crossed[primary] += 1
        for c in {c for c in cats[1:] if c != primary}:
            pairs[(primary, c)] += 1
        for name in tools_in(f"{r['title']} {r['abstract']}"):
            tool_field[name][primary] += 1
            tool_total[name] += 1
            if len(examples[name]) < 3:
                examples[name].append(r["id"])
    fields = {}
    for f, n in by_field.most_common():
        named = {t: c[f] for t, c in tool_field.items() if c[f]}
        lifts = {
            t: (k / n) / (tool_total[t] / total) for t, k in named.items() if k >= 5 and tool_total[t] >= 20
        }
        fields[f] = {
            "name": FIELDS[f][0],
            "mathlib": FIELDS[f][1],
            "papers": n,
            "cross_listed": round(crossed[f] / n, 3),
            "top_tools": [[t, k] for t, k in sorted(named.items(), key=lambda kv: -kv[1])[:8]],
            "distinctive": [
                [t, round(v, 1)] for t, v in sorted(lifts.items(), key=lambda kv: -kv[1]) if v >= 2
            ][:5],
        }
    tags = {name: tag for name, tag, _ in TOOLS}
    # A tool reaches a field when at least 1% of the field's papers (and 5 papers) name it.
    reach = {
        t: sum(1 for f, k in c.items() if k >= 5 and k / by_field[f] >= 0.01) for t, c in tool_field.items()
    }
    tag_reach: dict[str, list[int]] = defaultdict(list)
    for name, _, _ in TOOLS:
        tag_reach[tags[name]].append(reach.get(name, 0))
    return {
        "papers": total,
        "fields": fields,
        "tools": {
            name: {
                "tag": tags[name],
                "papers": tool_total[name],
                "fields_reached": reach.get(name, 0),
                "examples": examples[name],
            }
            for name, _, _ in TOOLS
        },
        "tag_reach": {
            t: round(sum(v) / len(v), 1) for t, v in sorted(tag_reach.items(), key=lambda kv: kv[0])
        },
        "pairs": [[a, b, k] for (a, b), k in pairs.most_common(15)],
    }


def spearman(xs: list[float], ys: list[float]) -> float:
    """Spearman's rank correlation, ties given their mean rank."""

    def ranks(v: list[float]) -> list[float]:
        order = sorted(range(len(v)), key=lambda i: v[i])
        out = [0.0] * len(v)
        i = 0
        while i < len(order):
            j = i
            while j + 1 < len(order) and v[order[j + 1]] == v[order[i]]:
                j += 1
            for k in range(i, j + 1):
                out[order[k]] = (i + j) / 2
            i = j + 1
        return out

    rx, ry = ranks(xs), ranks(ys)
    mx, my = sum(rx) / len(rx), sum(ry) / len(ry)
    cov = sum((a - mx) * (b - my) for a, b in zip(rx, ry, strict=True))
    sx = math.sqrt(sum((a - mx) ** 2 for a in rx))
    sy = math.sqrt(sum((b - my) ** 2 for b in ry))
    return round(cov / (sx * sy), 2) if sx and sy else 0.0


def compare_with_atlas(p: dict, atlas: dict) -> dict:
    """Do the fields whose Mathlib proofs borrow most also cross-list most on arXiv?"""
    rows = []
    for f, x in p["fields"].items():
        m = x["mathlib"]
        if m and m in atlas.get("fields", {}) and x["papers"] >= 50:
            rows.append((f, m, x["cross_listed"], atlas["fields"][m]["cites_own_field"]))
    if len(rows) < 3:
        return {"fields": len(rows), "spearman": None, "rows": rows}
    rho = spearman([r[2] for r in rows], [1 - r[3] for r in rows])
    return {"fields": len(rows), "spearman": rho, "rows": rows}


# --- the digest --------------------------------------------------------------------------------


def markdown(p: dict, cmp: dict, source: str) -> str:
    link = "https://arxiv.org/abs/"
    tr = p["tag_reach"]
    out = [
        "# Papers to tools: what arXiv's mathematics names",
        "",
        f"*Generated by `python -m semagram papers` from {p['papers']:,} arXiv mathematics papers "
        f"({source}). Counts and identifiers only; no abstract is copied.*",
        "",
        f"**Result:** of the tool tags, {max(tr, key=tr.get)} tools are named across the most fields "
        f"({max(tr.values())} of {len(p['fields'])} on average) and {min(tr, key=tr.get)} tools across "
        f"the fewest ({min(tr.values())}).",
    ]
    if cmp.get("spearman") is not None:
        out[-1] += (
            f" Across {cmp['fields']} fields, how often a field's papers are cross-listed and how much "
            f"its Mathlib proofs cite other fields have rank correlation {cmp['spearman']}."
        )
    out += [
        "",
        "A field is a paper's primary arXiv category. A tool is a phrase in the title or abstract, so "
        "these are shares of papers that *name* a tool, which is rougher than the atlas's count of "
        "tools that Mathlib's proofs *use*.",
        "",
        "## How far each kind of tool travels",
        "",
        "A tool reaches a field when at least 1% of the field's papers, and at least 5, name it.",
        "",
        "| tag | fields reached, on average |",
        "|---|---|",
        *[f"| {t} | {v} |" for t, v in sorted(tr.items(), key=lambda kv: -kv[1])],
        "",
        "| tool | tag | papers | fields reached | examples |",
        "|---|---|---|---|---|",
    ]
    tools = sorted(p["tools"].items(), key=lambda kv: (-kv[1]["fields_reached"], -kv[1]["papers"]))
    for name, t in tools:
        ex = ", ".join(f"[{i}]({link}{i})" for i in t["examples"])
        out.append(f"| {name} | {t['tag']} | {t['papers']:,} | {t['fields_reached']} | {ex} |")
    out += [
        "",
        "## Fields",
        "",
        "| field | papers | cross-listed | tools named most | distinctive (× the average) |",
        "|---|---|---|---|---|",
    ]
    for f, x in p["fields"].items():
        top = ", ".join(f"{t} {k}" for t, k in x["top_tools"][:5])
        dist = ", ".join(f"{t} ×{v}" for t, v in x["distinctive"][:3])
        out.append(f"| {x['name']} ({f}) | {x['papers']:,} | {x['cross_listed']:.0%} | {top} | {dist} |")
    if cmp.get("rows"):
        out += [
            "",
            "## Against the atlas",
            "",
            "Does a field that borrows on arXiv (its papers are cross-listed) also borrow in Mathlib (its "
            "proofs cite lemmas from other fields)?",
            "",
            "| arXiv field | Mathlib field | cross-listed on arXiv | Mathlib citations from its own field |",
            "|---|---|---|---|",
            *[
                f"| {a} | {m} | {c:.0%} | {o:.0%} |"
                for a, m, c, o in sorted(cmp["rows"], key=lambda r: -r[2])
            ],
        ]
    out += [
        "",
        "## Fields that share papers most",
        "",
        "| primary | also listed in | papers |",
        "|---|---|---|",
        *[f"| {FIELDS[a][0]} | {FIELDS[b][0]} | {k:,} |" for a, b, k in p["pairs"]],
        "",
    ]
    return "\n".join(out)


def write(out: Path, source: str) -> dict:
    p = build(records(out))
    atlas_file = paths.root() / "atlas" / "atlas.json"
    atlas = json.loads(atlas_file.read_text(encoding="utf-8")) if atlas_file.exists() else {}
    cmp = compare_with_atlas(p, atlas)
    p["against_atlas"] = cmp
    dest = paths.root() / "atlas"
    paths.write_atomic(dest / "papers.md", markdown(p, cmp, source))
    paths.write_atomic(dest / "papers.json", json.dumps(p, ensure_ascii=False, indent=1) + "\n")
    return p
