"""The progress page: what Semagram is and where it stands, read from the repository's own files.

Nothing on the page is typed by hand. Each section comes from files the loop already keeps:

- what it is: the first paragraph of README.md;
- counts: semagrams, the Lean library, cycles, walkthroughs, notes, hypotheses;
- directions and their weights: `loop/directions.json`;
- news, ranked by tier: `loop/news.json` (semagram/news.py);
- hypotheses, each with the test that would settle it: `loop/hypotheses.json`;
- tools and methods: the Lean library's theorems and definitions, and the method semagrams;
- research digested: the cycle records in `cycles/`, and generated digests such as `atlas/`;
- problems: semagrams not yet proved, and the problems in `problems/`.

`python -m semagram check` validates the two JSON files, so the page never shows a weight that
does not add up or a hypothesis with no test.
"""

from __future__ import annotations

import json
import re
from collections import Counter
from pathlib import Path

from . import news, notes, paths, sgm, tree, walkthrough

HYPOTHESIS_STATUSES = ("open", "testing", "supported", "refuted")
DECL_RE = re.compile(
    r"(?:/--(?P<doc>(?:(?!-/).)*?)-/\s*)?^(?P<kind>theorem|lemma|def|abbrev|structure)\s+(?P<name>[^\s(:{]+)",
    re.S | re.M,
)
NAMESPACE_RE = re.compile(r"^namespace\s+(\S+)", re.M)


def _find(rel: str) -> Path:
    """A file of the project: the data root first, then the code's own checkout."""
    for base in (paths.root(), paths.CODE):
        if (base / rel).exists():
            return base / rel
    return paths.root() / rel


def _load_json(rel: str) -> dict:
    p = _find(rel)
    if not p.exists():
        return {}
    return json.loads(p.read_text(encoding="utf-8"))


def _squash(text: str) -> str:
    return " ".join(text.split())


def about() -> str:
    """The README's opening paragraph, which says what Semagram is."""
    text = _find("README.md").read_text(encoding="utf-8")
    paras = [p for p in text.split("\n\n") if p.strip() and not p.lstrip().startswith(("#", ">", "```"))]
    return _squash(paras[0]) if paras else ""


def directions() -> dict:
    return _load_json("loop/directions.json")


def hypotheses() -> dict:
    return _load_json("loop/hypotheses.json")


def problems_in_plan() -> list[str]:
    """What is wrong with the directions and hypotheses files, for `check`."""
    out: list[str] = []
    d = directions().get("directions", [])
    ids = [x.get("id") for x in d]
    if d and sum(int(x.get("weight", 0)) for x in d) != 100:
        out.append("loop/directions.json: the weights must add up to 100")
    if len(set(ids)) != len(ids):
        out.append("loop/directions.json: two directions share an id")
    for x in d:
        if not x.get("title") or not x.get("why"):
            out.append(f"loop/directions.json: {x.get('id')}: needs a title and a why")
    seen: set[str] = set()
    for h in hypotheses().get("hypotheses", []):
        hid = h.get("id", "?")
        if hid in seen:
            out.append(f"loop/hypotheses.json: {hid}: the id is used twice")
        seen.add(hid)
        if h.get("status") not in HYPOTHESIS_STATUSES:
            out.append(f"loop/hypotheses.json: {hid}: status must be one of {', '.join(HYPOTHESIS_STATUSES)}")
        if not h.get("claim") or not h.get("test"):
            out.append(f"loop/hypotheses.json: {hid}: needs a claim and the test that would settle it")
        if d and h.get("direction") not in ids:
            out.append(
                f"loop/hypotheses.json: {hid}: direction {h.get('direction')!r} is not in directions.json"
            )
        if h.get("status") in ("supported", "refuted") and not h.get("evidence"):
            out.append(f"loop/hypotheses.json: {hid}: a settled hypothesis needs its evidence")
    return out


def lean_library() -> list[dict]:
    """Each file of the Lean library: its title and its theorems and definitions, with their docs."""
    folder = _find("lean/Semagram")
    files = []
    for p in sorted(folder.glob("*.lean")):
        text = p.read_text(encoding="utf-8")
        head = re.match(r"\s*/-(?!-)(.*?)-/", text, re.S)
        ns = NAMESPACE_RE.search(text)
        prefix = f"{ns.group(1)}." if ns else ""
        decls = [
            {
                "kind": m.group("kind"),
                "name": prefix + m.group("name"),
                "doc": _squash(m.group("doc") or ""),
            }
            for m in DECL_RE.finditer(text)
        ]
        files.append(
            {
                "file": f"lean/Semagram/{p.name}",
                "title": next((ln.strip() for ln in head.group(1).splitlines() if ln.strip()), p.stem)
                if head
                else p.stem,
                "decls": decls,
            }
        )
    return files


def _first_line(text: str) -> str:
    return next((ln.strip() for ln in text.splitlines() if ln.strip() and not ln.startswith("#")), "")


def _summary(text: str) -> str:
    """A record's result paragraph if it has one, else its first paragraph."""
    paras = [
        _squash(p) for p in text.split("\n\n") if p.strip() and not p.lstrip().startswith(("#", "|", "```"))
    ]
    result = next((p for p in paras if p.startswith("**Result:**")), None)
    # An italic line ("*Generated by ...*", "*4 Dec 2026. ...*") is a byline, not the substance.
    plain = [p for p in paras if not (p.startswith("*") and p.endswith("*") and not p.startswith("**"))]
    first = (plain or paras or [""])[0]
    return (result or first).removeprefix("**Result:**").strip()


def research() -> list[dict]:
    """What has been read and digested: cycle records, then generated digests such as the atlas."""
    out = []
    for folder in ("cycles", "atlas", "research"):
        base = _find(folder)
        if not base.is_dir():
            continue
        for p in sorted(base.glob("*.md")):
            if folder == "cycles" and p.name.lower() == "readme.md":
                continue
            text = p.read_text(encoding="utf-8")
            title = next((ln.lstrip("# ").strip() for ln in text.splitlines() if ln.startswith("# ")), p.stem)
            out.append(
                {"kind": folder, "file": f"{folder}/{p.name}", "title": title, "summary": _summary(text)}
            )
    return out


def build() -> dict:
    sgs, sgm_problems = sgm.load_dir(paths.semagrams())
    lean = lean_library()
    decls = [d for f in lean for d in f["decls"]]
    note_list = notes.list_notes()
    wts = [walkthrough.summary(p.stem) for p in walkthrough.files()]
    answered = {p.stem for p in paths.answers().glob("S*.md")} if paths.answers().exists() else set()
    hyp = hypotheses()
    status = Counter(s.status for s in sgs)
    fields = Counter(f for s in sgs for f in s.fields)
    tags = Counter(t for s in sgs for t in s.tags)
    research_list = research()
    open_sgs = [s for s in sgs if s.status not in ("proved", "explained")]
    problem_files = sorted(_find("problems").glob("*.md")) if _find("problems").is_dir() else []
    trees, tree_problems = tree.load_all()
    return {
        "about": about(),
        "counts": {
            "semagrams": len(sgs),
            "proved": status.get("proved", 0) + status.get("explained", 0),
            "theorems": sum(1 for d in decls if d["kind"] in ("theorem", "lemma")),
            "definitions": sum(1 for d in decls if d["kind"] not in ("theorem", "lemma")),
            "checks": sum(len(s.checks) for s in sgs),
            "cycles": sum(1 for r in research_list if r["kind"] == "cycles"),
            "walkthroughs": len(wts),
            "answered": len(answered),
            "notes": len(note_list),
            "notes_acted_on": sum(1 for n in note_list if n["outcome"]),
            "hypotheses": len(hyp.get("hypotheses", [])),
        },
        "status": dict(status),
        "fields": dict(fields.most_common()),
        "tags": dict(tags.most_common()),
        "news": {"tiers": news.TIERS, "items": news.ranked(news.load())},
        "directions": directions(),
        "hypotheses": hyp,
        "methods": [
            {
                "id": s.id,
                "title": s.title,
                "claim": s.headers.get("claim", ""),
                "fields": s.fields,
                "tags": s.tags,
                "status": s.status,
            }
            for s in sgs
            if s.headers.get("level") == "method"
        ],
        "lean": lean,
        "research": research_list,
        "problems": [
            {
                "id": s.id,
                "title": s.title,
                "claim": s.headers.get("claim", ""),
                "status": s.status,
                "file": f"semagrams/{s.id}.sgm",
            }
            for s in open_sgs
        ]
        + [
            {
                "id": p.stem,
                "title": _first_line(p.read_text(encoding="utf-8")),
                "claim": "",
                "status": "problem",
                "file": f"problems/{p.name}",
            }
            for p in problem_files
        ],
        "trees": [
            {
                "id": t.id,
                "title": t.title,
                "claim": t.headers.get("claim", ""),
                "status": t.status,
                "met": t.met(),
            }
            for t in trees
        ],
        "plan_problems": problems_in_plan() + [str(p) for p in sgm_problems] + tree_problems,
    }
