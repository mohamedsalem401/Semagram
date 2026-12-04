"""Isabelle's own HOL library, read as text, beside the Archive of Formal Proofs built on it.

The Isabelle distribution ships its HOL library with the prover: `Main` and the sessions under
`src/HOL` (Analysis, Number_Theory, Probability and others). `python -m semagram isabelle` reads a
sparse, shallow clone of github.com/isabelle-prover/mirror-isabelle (by default the git-ignored
`.semagram/corpus/isabelle/mirror-isabelle`; BSD-3-Clause), never builds or runs it, and writes
`atlas/isabelle.md` and `atlas/isabelle.json`. It reads theories exactly as `afp.py` reads the AFP,
so the two compare:

- a session is a folder of `src/HOL`; theories directly in `src/HOL` are `Main`;
- examples, tests and tool demonstrations are left out;
- a session gets an AFP field only where one clearly matches it (`FIELDS`); the rest count in the
  totals only.
"""

from __future__ import annotations

import json
import re
import subprocess
from collections import defaultdict
from pathlib import Path

from . import afp, paths

REPO = "isabelle-prover/mirror-isabelle"
LICENSE = "BSD-3-Clause"
GAP = 5.0  # points of automation within which a field counts as alike (H12)
MIN_THEOREMS = 200  # a session or field needs this many theorems for a row

# Sessions of src/HOL and the AFP field each clearly belongs to.
FIELDS = {
    "Algebra": "Algebra",
    "Computational_Algebra": "Algebra",
    "New_Algebra": "Algebra",
    "Hahn_Banach": "Analysis",
    "Analysis": "Analysis",
    "Complex_Analysis": "Analysis",
    "Nonstandard_Analysis": "Analysis",
    "Real_Asymp": "Analysis",
    "Number_Theory": "Number theory",
    "Probability": "Probability theory",
    "Combinatorics": "Combinatorics",
    "Cardinals": "Set theory",
    "Lattice": "Order",
    "Homology": "Topology",
    "Data_Structures": "Data structures",
    "Bali": "Programming languages",
    "MicroJava": "Programming languages",
    "NanoJava": "Programming languages",
    "IMP": "Programming languages",
    "IMPP": "Programming languages",
    "Hoare": "Programming languages",
    "Hoare_Parallel": "Programming languages",
    "IOA": "Concurrency",
    "TLA": "Concurrency",
    "UNITY": "Concurrency",
    "Auth": "Security",
    "SET_Protocol": "Security",
}
# Examples, tests and demonstrations of tools, not library.
SKIP = re.compile(
    r"(?:Examples?|_Test|Tests?)$|^(?:ex|document|Induct|Import|Tools|Mirabelle|Mutabelle|TPTP|Proofs|Spec_Check)$"
)


def corpus() -> Path:
    return paths.state() / "corpus" / "isabelle" / "mirror-isabelle"


def session_of(rel: str) -> str | None:
    """The session a theory under `src/HOL` belongs to, or None if it is an example or a test."""
    parts = rel.split("/")
    if len(parts) == 1:
        return "Main"
    return None if SKIP.search(parts[0]) else parts[0]


def read(hol: Path) -> dict[str, dict]:
    """Each session's theorems (the methods each names) and its escapes."""
    out: dict[str, dict] = defaultdict(lambda: {"theorems": [], "escapes": 0})
    for p in sorted(hol.rglob("*.thy")):
        session = session_of(p.relative_to(hol).as_posix())
        if session is None:
            continue
        code = afp.code_of(p.read_text(encoding="utf-8", errors="replace"))
        out[session]["theorems"] += afp.theorems_in(code)
        out[session]["escapes"] += sum(len(re.findall(rf"\b{e}\b", code)) for e in afp.ESCAPES)
    return dict(out)


def build(sessions: dict[str, dict], afp_digest: dict | None) -> dict:
    every = [ms for s in sessions.values() for ms in s["theorems"]]
    rows = []
    by_field: dict[str, list[list[str]]] = defaultdict(list)
    for name, s in sorted(sessions.items(), key=lambda kv: -len(kv[1]["theorems"])):
        if name in FIELDS:
            by_field[FIELDS[name]] += s["theorems"]
        if len(s["theorems"]) < MIN_THEOREMS:
            continue
        p = afp.profile(s["theorems"])
        rows.append(
            {
                "session": name,
                "field": FIELDS.get(name),
                "theorems": p["theorems"],
                "automation": p["automation"],
                "hammer": p["hammer"],
                "top_methods": list(p["methods"].items())[:3],
                "escapes": s["escapes"],
            }
        )
    afp_fields = {f["field"]: f for f in (afp_digest or {}).get("fields", [])}
    fields = []
    for f, ths in sorted(by_field.items(), key=lambda kv: -len(kv[1])):
        if len(ths) < MIN_THEOREMS:
            continue
        p = afp.profile(ths)
        a = afp_fields.get(f)
        fields.append(
            {
                "field": f,
                "theorems": p["theorems"],
                "automation": p["automation"],
                "afp_theorems": a["theorems"] if a else None,
                "afp_automation": a["automation"] if a else None,
                "gap": round(a["automation"] - p["automation"], 1) if a else None,
            }
        )
    shared = [f for f in fields if f["gap"] is not None]
    off = [f["field"] for f in shared if abs(f["gap"]) > GAP]
    total = afp.profile(every)
    return {
        "theorems": len(every),
        "sessions": len(sessions),
        "all": total,
        "afp_all": (afp_digest or {}).get("all"),
        "rows": rows,
        "fields": fields,
        "h12": {
            "fields": len(shared),
            "off": off,
            "within": len(shared) - len(off),
            "verdict": "refuted" if len(off) * 3 > len(shared) else "supported",
        },
        "license": LICENSE,
    }


def describe(folder: Path) -> str:
    head = subprocess.run(
        ["git", "-C", str(folder), "log", "-1", "--format=%h %cs"], capture_output=True, text=True
    ).stdout.split()
    return f"{REPO} at {head[0]} ({head[1]})" if len(head) == 2 else REPO


def _row(cells: list) -> str:
    return "| " + " | ".join(str(c) for c in cells) + " |"


def _pct(x: float | None) -> str:
    return "" if x is None else f"{x}%"


def markdown(r: dict, source: str) -> str:
    a, h, fa = r["all"], r["h12"], r["afp_all"]
    out = [
        "# Isabelle's own HOL library beside the AFP",
        "",
        f"*Generated by `python -m semagram isabelle` from {source} ({r['license']}), `src/HOL` read as text "
        "and never built; do not edit by hand. Counted as [afp.md](afp.md) counts the AFP.*",
        "",
        f"{r['theorems']:,} theorems in {r['sessions']} sessions, examples and tests left out. Automation "
        f"{a['automation']}% of tagged method uses ({a['automation_with_search']}% counting proof search); "
        f"{a['hammer']}% of theorems replay a Sledgehammer proof (`metis`, `smt` or `meson`)."
        + (
            f" The AFP, for comparison: automation {fa['automation']}%, Sledgehammer {fa['hammer']}%."
            if fa
            else ""
        ),
        "",
        "## Sessions",
        "",
        _row(["session", "AFP field", "theorems", "automation", "Sledgehammer", "methods used most"]),
        _row(["---", "---", "---:", "---:", "---:", "---"]),
        *(
            _row(
                [
                    s["session"],
                    s["field"] or "",
                    f"{s['theorems']:,}",
                    _pct(s["automation"]),
                    _pct(s["hammer"]),
                    ", ".join(f"`{m}` {x}%" for m, x in s["top_methods"]),
                ]
            )
            for s in r["rows"]
        ),
        "",
        "## Field by field against the AFP",
        "",
        "Hypothesis H12 in [loop/hypotheses.json](../loop/hypotheses.json): an AFP field leans on "
        f"automation as much as the same field of Isabelle's own library, within {GAP:g} points.",
        "",
        _row(["field", "HOL library", "automation", "AFP", "automation", "gap (AFP minus library)"]),
        _row(["---", "---:", "---:", "---:", "---:", "---:"]),
        *(
            _row(
                [
                    f["field"],
                    f"{f['theorems']:,}",
                    _pct(f["automation"]),
                    "" if f["afp_theorems"] is None else f"{f['afp_theorems']:,}",
                    _pct(f["afp_automation"]),
                    "" if f["gap"] is None else f"{f['gap']:+}",
                ]
            )
            for f in r["fields"]
        ),
        "",
        f"{h['within']} of {h['fields']} shared fields are within {GAP:g} points"
        + (f"; outside: {', '.join(h['off'])}." if h["off"] else ".")
        + f" By the test written before the count, H12 is {h['verdict']}.",
        "",
    ]
    return "\n".join(out)


def write(folder: Path | None = None, root: Path | None = None) -> dict:
    root = root or paths.root()
    folder = folder or corpus()
    afp_path = root / "atlas" / "afp.json"
    afp_digest = json.loads(afp_path.read_text(encoding="utf-8")) if afp_path.is_file() else None
    r = build(read(folder / "src" / "HOL"), afp_digest)
    paths.write_atomic(root / "atlas" / "isabelle.md", markdown(r, describe(folder)))
    paths.write_atomic(root / "atlas" / "isabelle.json", json.dumps(r, ensure_ascii=False, indent=1) + "\n")
    return r
