"""Every library on one page: the digests side by side, and what holds across them.

`python -m semagram libraries` reads only the digests' JSON (`atlas/*.json` and
`research/oeis-conjectures.json`), never a corpus, so it is quick and needs no download. It writes
`atlas/libraries.md` and `atlas/libraries.json`:

- one row per digest: what was read, how much, and its automation share where it has one;
- borrowing between fields, where two digests measure it;
- automation by field in Mathlib, the AFP and the AI-written proofs (hypothesis H10), compared on
  the AMS subjects (MSC2020) they share; a library's field counts under the one subject it maps to.
"""

from __future__ import annotations

import json
from pathlib import Path

from . import papers, paths
from .msc import subject
from .provers import MSC as PROVER_MSC

AUTOMATION = ("computational", "analytic")
MIN_SHARED = 4  # subjects two libraries must share for a rank correlation
# Mathlib's top-level folders and the AFP's topics, each beside the one AMS subject it is mostly about.
MATHLIB_MSC = {
    "NumberTheory": 11,
    "Combinatorics": 5,
    "Geometry": 51,
    "Analysis": 26,
    "Topology": 54,
    "Order": 6,
    "CategoryTheory": 18,
    "Probability": 60,
    "MeasureTheory": 28,
    "SetTheory": 3,
    "LinearAlgebra": 15,
    "GroupTheory": 20,
    "RingTheory": 13,
    "FieldTheory": 12,
    "AlgebraicGeometry": 14,
    "Dynamics": 37,
    "Computability": 68,
    "InformationTheory": 94,
}
AFP_MSC = {
    "Number theory": 11,
    "Combinatorics": 5,
    "Geometry": 51,
    "Analysis": 26,
    "Topology": 54,
    "Order": 6,
    "Category theory": 18,
    "Probability theory": 60,
    "Measure and integration": 28,
    "Set theory": 3,
    "Computability": 68,
    "Games and economics": 91,
}


def _load(root: Path, name: str) -> dict | None:
    p = root / name
    return json.loads(p.read_text(encoding="utf-8")) if p.is_file() else None


def automation_by_subject(
    atlas: dict | None,
    afp: dict | None,
    agents: dict | None,
    provers: dict | None = None,
    isabelle: dict | None = None,
) -> dict:
    """Each library's automation share by AMS subject, and how the libraries' rankings agree."""
    series: dict[str, dict[int, float]] = {}
    if atlas:
        series["Mathlib"] = {
            MATHLIB_MSC[f]: round(sum(v["tags"].get(t, 0.0) for t in AUTOMATION), 1)
            for f, v in atlas["fields"].items()
            if f in MATHLIB_MSC
        }
    if afp:
        series["AFP"] = {AFP_MSC[f["field"]]: f["automation"] for f in afp["fields"] if f["field"] in AFP_MSC}
    if isabelle:
        series["Isabelle HOL"] = {
            AFP_MSC[f["field"]]: f["automation"] for f in isabelle["fields"] if f["field"] in AFP_MSC
        }
    if agents and agents.get("by_subject"):
        series["AI proofs"] = {s["code"]: s["automation"] for s in agents["by_subject"]}
    for sysm in (provers or {}).get("systems", []):
        best: dict[int, tuple[int, float]] = {}  # subject -> (theorems, automation) of its largest field
        for f, p in sysm["fields"].items():
            code = PROVER_MSC.get(f)
            if code is not None and p["theorems"] > best.get(code, (0, 0.0))[0]:
                best[code] = (p["theorems"], p["automation"])
        series[sysm["system"]] = {c: a for c, (_, a) in best.items()}
    names = list(series)
    pairs = []
    for i, a in enumerate(names):
        for b in names[i + 1 :]:
            common = sorted(set(series[a]) & set(series[b]))
            rho = (
                papers.spearman([series[a][c] for c in common], [series[b][c] for c in common])
                if len(common) >= MIN_SHARED
                else None
            )
            pairs.append({"a": a, "b": b, "subjects": len(common), "spearman": rho})
    shared = sorted(
        c for c in set().union(*map(set, series.values())) if sum(c in s for s in series.values()) >= 2
    )
    rows = [[subject(c), *[series[n].get(c) for n in names]] for c in shared]
    return {"libraries": names, "rows": rows, "pairs": pairs}


def build(root: Path) -> dict:
    atlas = _load(root, "atlas/atlas.json")
    agents = _load(root, "atlas/agents.json")
    afp = _load(root, "atlas/afp.json")
    mm = _load(root, "atlas/metamath.json")
    fc = _load(root, "atlas/conjectures.json")
    arxiv = _load(root, "atlas/papers.json")
    oeis = _load(root, "research/oeis-conjectures.json")
    prose = _load(root, "atlas/prose.json")
    provers = _load(root, "atlas/provers.json")
    projects = _load(root, "atlas/projects.json")
    isabelle = _load(root, "atlas/isabelle.json")
    rows = []
    if atlas:
        auto = agents["automation_share"]["mathlib"] if agents else None
        rows.append(
            ["Mathlib", "Lean 4", "theorems", atlas["theorems"], len(atlas["fields"]), auto, "README.md"]
        )
    if agents:
        rows.append(
            [
                "AI-written proofs (lefttosolve.com)",
                "Lean 4",
                "theorems",
                agents["ai"]["theorems"],
                len(agents.get("by_subject") or []) or None,  # AMS subjects with enough proofs
                agents["automation_share"]["ai"],
                "agents.md",
            ]
        )
    if projects:
        bp = projects["by_people"]
        rows.append(
            [
                "Lean research projects outside Mathlib",
                "Lean 4",
                "theorems",
                bp["theorems"],
                None,
                bp["automation"],
                "projects.md",
            ]
        )
    if afp:
        rows.append(
            [
                "Archive of Formal Proofs",
                "Isabelle",
                "theorems",
                afp["theorems"],
                len(afp["fields"]),
                afp["all"]["automation"],
                "afp.md",
            ]
        )
    if isabelle:
        rows.append(
            [
                "Isabelle's own HOL library",
                "Isabelle",
                "theorems",
                isabelle["theorems"],
                len(isabelle["fields"]),
                isabelle["all"]["automation"],
                "isabelle.md",
            ]
        )
    for sysm in (provers or {}).get("systems", []):
        lang = "Rocq" if sysm["system"] == "Rocq" else "HOL Light"
        name = "Mathematical Components and its users" if lang == "Rocq" else "HOL Light's library"
        a = sysm["all"]
        rows.append(
            [name, lang, "theorems", a["theorems"], len(sysm["fields"]), a["automation"], "provers.md"]
        )
    if mm:
        rows.append(
            ["set.mm", "Metamath", "theorems", mm["theorems"], len(mm["fields"]), None, "metamath.md"]
        )
    if prose:
        rows.append(
            [
                "ProofWiki",
                "prose",
                "theorems",
                prose["theorems"],
                sum(f["field"] != "No field" for f in prose["fields"]),
                None,
                "prose.md",
            ]
        )
    if fc:
        rows.append(
            [
                "formal-conjectures",
                "Lean 4",
                "statements",
                fc["statements"],
                len(fc["subjects"]),
                None,
                "conjectures.md",
            ]
        )
    if arxiv:
        rows.append(
            [
                "arXiv mathematics",
                "abstracts",
                "papers",
                arxiv["papers"],
                len(arxiv["fields"]),
                None,
                "papers.md",
            ]
        )
    if oeis:
        s = oeis["summary"]
        rows.append(
            [
                "OEIS",
                "entries",
                "conjectures",
                s["conjectures"],
                None,
                None,
                "../research/oeis-conjectures.md",
            ]
        )
    borrowing = []
    if mm and mm.get("against_mathlib", {}).get("spearman") is not None:
        b = mm["against_mathlib"]
        borrowing.append(["set.mm's exact uses", "Mathlib's lemma citations", len(b["rows"]), b["spearman"]])
    if arxiv and arxiv.get("against_atlas", {}).get("spearman") is not None:
        b = arxiv["against_atlas"]
        borrowing.append(["arXiv cross-listing", "Mathlib's lemma citations", b["fields"], b["spearman"]])
    for key, other in (
        ("borrowing_mathlib", "Mathlib's lemma citations"),
        ("borrowing_setmm", "set.mm's exact uses"),
    ):
        b = (prose or {}).get("against", {}).get(key)
        if b and b["spearman"] is not None:
            borrowing.append(["ProofWiki's links", other, len(b["rows"]), b["spearman"]])
    return {
        "digests": rows,
        "borrowing": borrowing,
        "automation": automation_by_subject(atlas, afp, agents, provers, isabelle),
    }


def _row(cells: list) -> str:
    return "| " + " | ".join(str(c) for c in cells) + " |"


def _pct(x: float | None) -> str:
    return "" if x is None else f"{x}%"


def markdown(r: dict) -> str:
    auto = r["automation"]
    pairs = [p for p in auto["pairs"] if p["spearman"] is not None]
    out = [
        "# Every library on one page",
        "",
        "*Generated by `python -m semagram libraries` from the digests' own JSON; do not edit by hand.*",
        "",
        "Each digest reads one body of published mathematics as text and counts what its proofs use. This "
        "page sets them side by side.",
        "",
        _row(["digest", "system", "counted", "how many", "fields", "automation", "page"]),
        _row(["---", "---", "---", "---:", "---:", "---:", "---"]),
        *(
            _row([name, system, what, f"{n:,}", "" if f is None else f, _pct(a), f"[{page}]({page})"])
            for name, system, what, n, f, a, page in r["digests"]
        ),
        "",
        "Automation is the computational and analytic share of tactic or method uses, by the atlas's tags. "
        "It compares within a system, not across: Isabelle's `auto` does more per call than Lean's `simp`.",
        "",
        "## What holds across them",
        "",
    ]
    for a, b, n, rho in r["borrowing"]:
        out.append(f"- **Borrowing**, {a} against {b}, over {n} fields: Spearman {rho}.")
    for p in pairs:
        out.append(
            f"- **Automation by subject**, {p['a']} against {p['b']}, over {p['subjects']} subjects: "
            f"Spearman {p['spearman']}."
        )
    if r["borrowing"] or pairs:
        out += [
            "",
            "Borrowing is hypothesis H7 and automation H10 in "
            "[loop/hypotheses.json](../loop/hypotheses.json), which say what these numbers settle.",
        ]
    if auto["rows"]:
        out += [
            "",
            "## Automation by subject",
            "",
            "AMS subjects that at least two libraries cover.",
            "",
            _row(["subject", *auto["libraries"]]),
            _row(["---", *["---:"] * len(auto["libraries"])]),
            *(_row([s, *map(_pct, vals)]) for s, *vals in auto["rows"]),
        ]
    out.append("")
    return "\n".join(out)


def write(root: Path | None = None) -> dict:
    root = root or paths.root()
    r = build(root)
    paths.write_atomic(root / "atlas" / "libraries.md", markdown(r))
    paths.write_atomic(root / "atlas" / "libraries.json", json.dumps(r, ensure_ascii=False, indent=1) + "\n")
    return r
