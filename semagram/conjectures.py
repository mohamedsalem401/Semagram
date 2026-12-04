"""Open conjectures, formalised: google-deepmind/formal-conjectures, read as text.

formal-conjectures (github.com/google-deepmind/formal-conjectures, Apache-2.0) states open and
solved problems in Lean with Mathlib, mostly without proofs. Every statement carries a category
(`research open`, `research solved`, `textbook`, `API` or `test`), and most carry the AMS subjects
(MSC2020) they belong to and, where one exists, a link to a formal proof. Its folders say where a
problem comes from: Erdős problems, the OEIS, Wikipedia, MathOverflow and so on.
`python -m semagram conjectures` reads a checkout (by default the git-ignored
`.semagram/corpus/formal-conjectures`), never builds it, and writes `atlas/conjectures.md` and
`atlas/conjectures.json`:

- a statement is a `theorem` or `lemma` with a `category` attribute; its name is the full Lean
  name, namespaces included, which is also its id on lefttosolve.com;
- a statement with several AMS subjects counts under each;
- where lefttosolve.com's proofs are in the corpus, a statement it has a whole proof or disproof of
  is "settled there"; steps of a reduction do not count, so that is a lower bound.
"""

from __future__ import annotations

import json
import re
from collections import Counter, defaultdict
from pathlib import Path

from . import agents, paths

REPO = "https://github.com/google-deepmind/formal-conjectures.git"
LICENSE = "Apache-2.0"
CATEGORIES = ("research open", "research solved", "textbook", "API", "test")
STATEMENT = re.compile(
    r"@\[(?P<attrs>[^\]]*?\bcategory\b[^\]]*)\]\s*(?:/--.*?-/\s*)?(?:theorem|lemma)\s+(?P<name>[^\s:({\[]+)",
    re.S,
)
SCOPE = re.compile(r"^(?P<kind>namespace|section|end)\b[ \t]*(?P<name>[^\s-]*)", re.M)
CATEGORY = re.compile(r"\bcategory\s+(research\s+open|research\s+solved|textbook|API|test)\b")
AMS = re.compile(r"\bAMS((?:\s+\d+)+)")
PROOF = re.compile(r"\bformal_proof\s+using\s+(\w+)")
MSC = {
    0: "General", 1: "History", 3: "Logic and foundations", 5: "Combinatorics",
    6: "Order and lattices", 8: "General algebraic systems", 11: "Number theory",
    12: "Field theory and polynomials", 13: "Commutative algebra", 14: "Algebraic geometry",
    15: "Linear algebra and matrices", 16: "Associative rings", 17: "Nonassociative rings",
    18: "Category theory", 19: "K-theory", 20: "Group theory", 22: "Topological and Lie groups",
    26: "Real functions", 28: "Measure and integration", 30: "Complex functions",
    31: "Potential theory", 32: "Several complex variables", 33: "Special functions",
    34: "Ordinary differential equations", 35: "Partial differential equations",
    37: "Dynamical systems", 39: "Difference and functional equations",
    40: "Sequences and series", 41: "Approximation", 42: "Harmonic analysis",
    43: "Abstract harmonic analysis", 44: "Integral transforms", 45: "Integral equations",
    46: "Functional analysis", 47: "Operator theory", 49: "Calculus of variations",
    51: "Geometry", 52: "Convex and discrete geometry", 53: "Differential geometry",
    54: "General topology", 55: "Algebraic topology", 57: "Manifolds",
    58: "Global analysis", 60: "Probability", 62: "Statistics", 65: "Numerical analysis",
    68: "Computer science", 70: "Mechanics", 74: "Deformable solids", 76: "Fluid mechanics",
    78: "Optics", 80: "Thermodynamics", 81: "Quantum theory", 82: "Statistical mechanics",
    83: "Relativity", 85: "Astronomy", 86: "Geophysics", 90: "Operations research",
    91: "Game theory and economics", 92: "Biology", 93: "Control", 94: "Information theory",
    97: "Mathematics education",
}  # fmt: skip
TOP = 25


def corpus() -> Path:
    return paths.state() / "corpus" / "formal-conjectures"


def subject(code: int) -> str:
    return f"{MSC.get(code, 'Unknown')} ({code:02d})"


def read_file(text: str, source: str) -> list[dict]:
    """The statements of one file, each with its full name, category, subjects and proof kind."""
    scopes = [(m.start(), m.group("kind"), m.group("name")) for m in SCOPE.finditer(text)]
    out = []
    for m in STATEMENT.finditer(text):
        stack: list[tuple[str, str]] = []
        for pos, kind, name in scopes:
            if pos > m.start():
                break
            if kind == "end":
                if stack and stack[-1][1] == name:
                    stack.pop()
            else:
                stack.append((kind, name))
        name = m.group("name")
        if name.startswith("_root_."):
            full = name.removeprefix("_root_.")
        else:
            full = ".".join([n for k, n in stack if k == "namespace" and n] + [name])
        attrs = m.group("attrs")
        cat = CATEGORY.search(attrs)
        ams = AMS.search(attrs)
        proof = PROOF.search(attrs)
        out.append(
            {
                "name": full,
                "source": source,
                "category": " ".join(cat.group(1).split()) if cat else "unknown",
                "ams": sorted({int(c) for c in ams.group(1).split()}) if ams else [],
                "formal_proof": proof.group(1) if proof else None,
            }
        )
    return out


def read_all(folder: Path) -> list[dict]:
    out = []
    base = folder / "FormalConjectures"
    for p in sorted(base.rglob("*.lean")):
        source = p.relative_to(base).parts[0] if len(p.relative_to(base).parts) > 1 else "Other"
        out += read_file(p.read_text(encoding="utf-8", errors="replace"), source)
    return out


def _share(n: int, total: int) -> float:
    return round(100 * n / total, 1) if total else 0.0


def build(statements: list[dict], settled: dict[str, str] | None = None) -> dict:
    settled = settled or {}
    research = [s for s in statements if s["category"].startswith("research")]
    by_subject: dict[int, Counter] = defaultdict(Counter)
    by_source: dict[str, Counter] = defaultdict(Counter)
    for s in research:
        state = "open" if s["category"] == "research open" else "solved"
        there = settled.get(s["name"])
        for code in s["ams"] or [-1]:
            by_subject[code][state] += 1
            if there:
                by_subject[code][f"{state} {there}"] += 1
        by_source[s["source"]][state] += 1
        if there:
            by_source[s["source"]][f"{state} {there}"] += 1

    def row(key: str, c: Counter) -> dict:
        total = c["open"] + c["solved"]
        return {
            "key": key,
            "open": c["open"],
            "solved": c["solved"],
            "solved_share": _share(c["solved"], total),
            "open_settled_there": c["open proved"] + c["open disproved"],
        }

    subjects = sorted(
        (row(subject(code) if code >= 0 else "No subject", c) for code, c in by_subject.items()),
        key=lambda r: -(r["open"] + r["solved"]),
    )
    sources = sorted((row(k, c) for k, c in by_source.items()), key=lambda r: -(r["open"] + r["solved"]))
    names = {s["name"] for s in statements}
    stale = [
        {"name": s["name"], "subjects": [subject(c) for c in s["ams"]], "there": settled[s["name"]]}
        for s in research
        if s["category"] == "research open" and s["name"] in settled
    ]
    solved = [s for s in research if s["category"] == "research solved"]
    return {
        "statements": len(statements),
        "categories": {c: sum(1 for s in statements if s["category"] == c) for c in CATEGORIES},
        "formal_proofs": dict(Counter(s["formal_proof"] for s in solved if s["formal_proof"])),
        "solved_with_formal_proof": sum(1 for s in solved if s["formal_proof"]),
        "subjects": subjects,
        "sources": sources,
        "settled_there": {
            "matched": sum(1 for n in settled if n in names),
            "by_category": dict(
                Counter(f"{s['category']}: {settled[s['name']]}" for s in statements if s["name"] in settled)
            ),
        },
        "open_but_settled_there": sorted(stale, key=lambda x: x["name"]),
    }


def _row(cells: list) -> str:
    return "| " + " | ".join(str(c) for c in cells) + " |"


def markdown(r: dict, source: str) -> str:
    cats = r["categories"]
    subjects = [s for s in r["subjects"] if s["key"] != "No subject"]
    busiest = subjects[:3]
    big = [s for s in subjects if s["open"] + s["solved"] >= 30]
    most_solved = max(big, key=lambda s: s["solved_share"]) if big else None
    least_solved = min(big, key=lambda s: s["solved_share"]) if big else None
    there = r["settled_there"]
    stale = r["open_but_settled_there"]
    proofs = r["formal_proofs"]
    out = [
        "# Open conjectures, formalised: google-deepmind/formal-conjectures",
        "",
        f"*Generated by `python -m semagram conjectures` from {source}, read as text; do not edit by hand. "
        "The statements are Apache-2.0; only names and counts are copied here.*",
        "",
        f"**{r['statements']:,} statements**: {cats['research open']:,} open research problems, "
        f"{cats['research solved']:,} solved ones, {cats['textbook']:,} textbook problems, and "
        f"{cats['API']:,} lemmas and {cats['test']:,} tests around the definitions.",
        "",
        "## What it says",
        "",
        "- **Where the open problems are.** "
        + ", ".join(f"{s['key']} has {s['open']:,} open and {s['solved']:,} solved" for s in busiest)
        + ".",
    ]
    if most_solved and least_solved:
        out.append(
            f"- **Which fields get solved.** Of subjects with at least 30 research problems, "
            f"{most_solved['key']} has the largest share solved ({most_solved['solved_share']}%) and "
            f"{least_solved['key']} the smallest ({least_solved['solved_share']}%)."
        )
    out.append(
        f"- **Solved, and proved formally.** {r['solved_with_formal_proof']:,} of the "
        f"{cats['research solved']:,} solved problems link a formal proof: "
        + ", ".join(f"{n:,} {k.replace('_', ' ')}" for k, n in sorted(proofs.items(), key=lambda kv: -kv[1]))
        + "."
    )
    if there["matched"]:
        by = there["by_category"]
        out.append(
            f"- **lefttosolve.com.** It has a whole proof or disproof of {there['matched']:,} of these "
            f"statements: {by.get('research solved: proved', 0):,} solved problems proved again, "
            f"{by.get('research open: proved', 0):,} proofs and {by.get('research open: disproved', 0):,} "
            "disproofs of statements still tagged open. Each of those is either news formal-conjectures has "
            "not recorded or a statement that says less than the problem: a person has to look."
        )
    out += [
        "",
        "## By subject",
        "",
        "AMS subjects (MSC2020) of the research problems; a problem with several counts under each.",
        "",
        _row(["subject", "open", "solved", "solved share", "open, settled on lefttosolve"]),
        _row(["---", "---:", "---:", "---:", "---:"]),
        *(
            _row(
                [
                    s["key"],
                    f"{s['open']:,}",
                    f"{s['solved']:,}",
                    f"{s['solved_share']}%",
                    s["open_settled_there"],
                ]
            )
            for s in r["subjects"]
        ),
        "",
        "## By source",
        "",
        _row(["source", "open", "solved", "solved share", "open, settled on lefttosolve"]),
        _row(["---", "---:", "---:", "---:", "---:"]),
        *(
            _row(
                [
                    s["key"],
                    f"{s['open']:,}",
                    f"{s['solved']:,}",
                    f"{s['solved_share']}%",
                    s["open_settled_there"],
                ]
            )
            for s in r["sources"]
        ),
        "",
    ]
    if stale:
        shown = stale[:TOP]
        out += [
            "## Tagged open, settled on lefttosolve",
            "",
            f"{len(stale):,} statements; the first {len(shown)} by name"
            + (" (all of them are in the JSON)." if len(stale) > len(shown) else "."),
            "",
            _row(["statement", "subjects", "on lefttosolve"]),
            _row(["---", "---", "---"]),
            *(_row([f"`{s['name']}`", ", ".join(s["subjects"]), s["there"]]) for s in shown),
            "",
        ]
    return "\n".join(out)


def write(folder: Path, source: str, proofs: Path | None = None) -> dict:
    settled = agents.settled_in(proofs, "formal-conjectures") if proofs else {}
    r = build(read_all(folder), settled)
    out = paths.root() / "atlas"
    paths.write_atomic(out / "conjectures.md", markdown(r, source))
    paths.write_atomic(out / "conjectures.json", json.dumps(r, ensure_ascii=False, indent=1) + "\n")
    return r
