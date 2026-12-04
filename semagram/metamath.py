"""Metamath's set.mm, read as text: which earlier results each proof uses, field by field.

set.mm (github.com/metamath/set.mm, public domain under CC0) builds mathematics from logic and ZFC
set theory in one file, and every proof names the statements it uses: a compressed proof lists
them in parentheses, a normal proof spells out each step. So where the atlas guesses from tactic
names, here the uses are exact. `python -m semagram metamath` reads a checkout (by default the
git-ignored `.semagram/corpus/metamath/set.mm`), never runs it, and writes `atlas/metamath.md`
and `atlas/metamath.json`:

- a field is one of the file's parts (its `####` headings); the users' mathboxes are one field;
- a theorem is a `$p` statement of type `|-`; a proof uses an axiom, definition or theorem when it
  names it, and syntax and the theorem's own hypotheses are not uses; each counts once per proof;
- a proof's size is its number of steps as written, so a step a compressed proof reuses counts once;
- logic and the three set theories are the foundations; borrowing counts the uses outside them;
- a theorem depends on an axiom when the axiom is reachable through its uses.
"""

from __future__ import annotations

import json
import re
import statistics
from collections import Counter, defaultdict
from pathlib import Path

from . import papers, paths

REPO = "https://github.com/metamath/set.mm.git"
LICENSE = "CC0"
COMMENT = re.compile(r"\$\((.*?)\$\)", re.S)
PART = re.compile(r"^[ \t]*#{8,}[ \t]*\n[ \t]*(\S[^\n]*?)[ \t]*\n[ \t]*#{8,}[ \t]*$", re.M)
STATEMENTS = ("$a", "$p", "$e", "$f")
SKIPPED = ("$c", "$v", "$d")
MATHBOXES = "SUPPLEMENTARY MATERIAL (USERS' MATHBOXES)"
NAMES = {
    "CLASSICAL FIRST-ORDER LOGIC WITH EQUALITY": "Logic",
    "ZF (ZERMELO-FRAENKEL) SET THEORY": "ZF set theory",
    "ZFC (ZERMELO-FRAENKEL WITH CHOICE) SET THEORY": "ZFC set theory",
    "TG (TARSKI-GROTHENDIECK) SET THEORY": "TG set theory",
    "REAL AND COMPLEX NUMBERS": "Real and complex numbers",
    "ELEMENTARY NUMBER THEORY": "Number theory",
    "BASIC STRUCTURES": "Structures",
    "BASIC CATEGORY THEORY": "Category theory",
    "BASIC ORDER THEORY": "Order theory",
    "BASIC ALGEBRAIC STRUCTURES": "Algebra",
    "BASIC LINEAR ALGEBRA": "Linear algebra",
    "BASIC TOPOLOGY": "Topology",
    "BASIC REAL AND COMPLEX ANALYSIS": "Analysis",
    "BASIC REAL AND COMPLEX FUNCTIONS": "Real and complex functions",
    "SURREAL NUMBERS": "Surreal numbers",
    "ELEMENTARY GEOMETRY": "Geometry",
    "GRAPH THEORY": "Graph theory",
    "GUIDES AND MISCELLANEA": "Guides and miscellanea",
    "COMPLEX TOPOLOGICAL VECTOR SPACES (DEPRECATED)": "Complex vector spaces (deprecated)",
    "COMPLEX HILBERT SPACE EXPLORER (DEPRECATED)": "Hilbert space explorer (deprecated)",
    MATHBOXES: "Mathboxes",
}
# Axioms whose reach is worth showing: what depends on choice, on infinity, and so on.
AXIOMS = {
    "choice": ("ax-ac", "ax-ac2", "ax-cc", "ax-dc"),
    "infinity": ("ax-inf", "ax-inf2"),
    "regularity": ("ax-reg",),
    "completeness": ("ax-pre-sup",),
    "universes": ("ax-groth",),
}
TOP = 20
# set.mm's fields beside Mathlib's top-level folders, where one clearly matches.
MATHLIB = {
    "Number theory": "NumberTheory",
    "Category theory": "CategoryTheory",
    "Order theory": "Order",
    "Algebra": "Algebra",
    "Linear algebra": "LinearAlgebra",
    "Topology": "Topology",
    "Analysis": "Analysis",
    "Geometry": "Geometry",
    "Graph theory": "Combinatorics",
}


def corpus() -> Path:
    return paths.state() / "corpus" / "metamath" / "set.mm"


def field_name(title: str) -> str:
    return NAMES.get(title, title.capitalize())


def foundational(title: str) -> bool:
    return bool(re.search(r"\bLOGIC\b", title)) or title.endswith("SET THEORY")


def ordinary(field: dict) -> bool:
    """A field of mathematics proper: not the foundations, the mathboxes, a guide or deprecated."""
    name = field["field"]
    return (
        not field["foundation"]
        and name not in ("Mathboxes", "Guides and miscellanea")
        and ("deprecated" not in name)
    )


def _tokens(text: str):
    """The file's tokens in order, with ("part", title) where a part's heading stands."""
    pos = 0
    for m in COMMENT.finditer(text):
        yield from text[pos : m.start()].split()
        for h in PART.finditer(m.group(1)):
            yield ("part", h.group(1).strip())
        pos = m.end()
    yield from text[pos:].split()


def _proof(tokens: list[str]) -> tuple[list[str], int]:
    """The labels a proof names and its number of steps, for both of Metamath's formats."""
    if tokens[:1] == ["("]:
        end = tokens.index(")")
        letters = "".join(tokens[end + 1 :])
        return tokens[1:end], sum(1 for c in letters if "A" <= c <= "T" or c == "?")
    return [t for t in tokens if t != "?"], len(tokens)


def read(text: str) -> dict:
    """Every assertion (axioms, definitions, theorems) with its part, and every proof's uses."""
    parts: list[str] = []
    assertions: dict[str, tuple[str, int]] = {}  # label -> ("a" or "p", part), `|-` only
    proofs: list[dict] = []
    prev, label, kind, body = None, None, None, []
    for tok in _tokens(text):
        if isinstance(tok, tuple):
            parts.append(tok[1])
            continue
        if kind is None:
            if tok in STATEMENTS:
                label, kind, body = prev, tok, []
            elif tok in SKIPPED:
                label, kind, body = None, tok, []
            prev = tok
            continue
        if tok != "$.":
            body.append(tok)
            continue
        part = len(parts) - 1
        if kind in ("$a", "$p") and body[:1] == ["|-"]:
            assertions[label] = (kind[1], part)
            if kind == "$p":
                cut = body.index("$=")
                names, steps = _proof(body[cut + 1 :])
                uses = sorted({n for n in names if n in assertions and n != label})
                proofs.append({"label": label, "part": part, "uses": uses, "steps": steps})
        prev, label, kind, body = None, None, None, []
    return {"parts": parts, "assertions": assertions, "proofs": proofs}


def dependencies(db: dict) -> dict[str, int]:
    """For each assertion, the axioms it rests on, as bits over the `ax-` labels in file order."""
    bit = {lab: 1 << i for i, lab in enumerate(a for a in db["assertions"] if a.startswith("ax-"))}
    deps = {lab: b for lab, b in bit.items()}
    for p in db["proofs"]:  # in file order, so every use is already resolved
        d = 0
        for u in p["uses"]:
            d |= deps.get(u, 0)
        deps[p["label"]] = d
    return {"bits": bit, "deps": deps}


def _share(n: int, total: int) -> float:
    return round(100 * n / total, 1) if total else 0.0


def _needed(counts: Counter, fraction: float) -> int:
    """How many of the most used statements make up this fraction of all uses."""
    total, run = sum(counts.values()), 0
    for k, (_, c) in enumerate(counts.most_common(), 1):
        run += c
        if run >= fraction * total:
            return k
    return len(counts)


def build(db: dict) -> dict:
    parts, assertions, proofs = db["parts"], db["assertions"], db["proofs"]
    names = [field_name(t) for t in parts]
    found = {i for i, t in enumerate(parts) if foundational(t)}
    boxes = parts.index(MATHBOXES) if MATHBOXES in parts else None
    dep = dependencies(db)
    bits, deps = dep["bits"], dep["deps"]
    masks = {key: sum(bits.get(a, 0) for a in labels) for key, labels in AXIOMS.items()}
    box_axioms = [a for a in bits if boxes is not None and assertions[a][1] == boxes]
    box_mask = sum(bits[a] for a in box_axioms)

    uses = Counter()
    per_field: dict[int, dict] = defaultdict(lambda: {"theorems": 0, "steps": [], "own": 0, "found": 0})
    flows: Counter = Counter()
    exports: Counter = Counter()  # uses of a field's results by later, non-foundation fields
    pulled: Counter = Counter()  # uses of a field's results by the mathboxes
    used_by_field: dict[int, Counter] = defaultdict(Counter)
    reach: dict[int, Counter] = defaultdict(Counter)
    for p in proofs:
        f = per_field[p["part"]]
        f["theorems"] += 1
        f["steps"].append(p["steps"])
        for key, mask in masks.items():
            if deps[p["label"]] & mask:
                reach[p["part"]][key] += 1
        if deps[p["label"]] & box_mask:
            reach[p["part"]]["mathbox axioms"] += 1
        for u in p["uses"]:
            uses[u] += 1
            q = assertions[u][1]
            if q in found:
                f["found"] += 1
                continue
            used_by_field[p["part"]][u] += 1
            if q == p["part"]:
                f["own"] += 1
            else:
                flows[(p["part"], q)] += 1
                if p["part"] not in found:
                    exports[q] += 1
                if p["part"] == boxes:
                    pulled[q] += 1

    fields = []
    for i, name in enumerate(names):
        f = per_field.get(i)
        if not f:
            continue
        borrowed = sum(c for (a, _), c in flows.items() if a == i)
        outside = f["own"] + borrowed
        lenders = Counter({q: c for (a, q), c in flows.items() if a == i})
        fields.append(
            {
                "field": name,
                "foundation": i in found,
                "theorems": f["theorems"],
                "median_steps": statistics.median(f["steps"]),
                "uses_beyond_foundations": outside,
                "borrowed": _share(borrowed, outside),
                "lenders": [[names[q], _share(c, outside)] for q, c in lenders.most_common(3)],
                "reach": {k: _share(reach[i][k], f["theorems"]) for k in [*AXIOMS, "mathbox axioms"]},
                "top_tools": [[u, c] for u, c in used_by_field[i].most_common(3)],
                "exported": exports[i],
                "exported_per_theorem": round(exports[i] / f["theorems"], 2),
                "pulled_by_mathboxes_per_theorem": round(pulled[i] / f["theorems"], 2)
                if i != boxes
                else None,
            }
        )

    total_uses = sum(uses.values())
    everything = len(proofs)
    reach_all = {k: _share(sum(reach[i][k] for i in reach), everything) for k in [*AXIOMS, "mathbox axioms"]}
    kinds = Counter(k for k, _ in assertions.values())
    return {
        "theorems": everything,
        "axioms": len(bits),
        "definitions": sum(1 for a, (k, _) in assertions.items() if k == "a" and a.startswith("df-")),
        "other_axiomatic": kinds["a"] - len(bits),
        "fields": fields,
        "median_steps": statistics.median(p["steps"] for p in proofs) if proofs else 0,
        "median_uses": statistics.median(len(p["uses"]) for p in proofs) if proofs else 0,
        "uses": total_uses,
        "distinct_used": len(uses),
        "for_half": _needed(uses, 0.5),
        "for_80_percent": _needed(uses, 0.8),
        "most_used": [[u, names[assertions[u][1]], _share(c, everything)] for u, c in uses.most_common(TOP)],
        "flows": [
            [
                names[a],
                names[b],
                c,
                _share(c, next(f for f in fields if f["field"] == names[a])["uses_beyond_foundations"]),
            ]
            for (a, b), c in flows.most_common(TOP)
        ],
        "reach": reach_all,
        "mathbox_axioms": sorted(box_axioms),
    }


def against_mathlib(r: dict, atlas_fields: dict) -> dict:
    """Borrowing here beside borrowing in Mathlib (the atlas: lemmas cited from other folders)."""
    rows = []
    for name, folder in MATHLIB.items():
        f = next((f for f in r["fields"] if f["field"] == name), None)
        if f and folder in atlas_fields:
            rows.append(
                [name, folder, f["borrowed"], round(100 - atlas_fields[folder]["cites_own_field"], 1)]
            )
    rho = papers.spearman([x[2] for x in rows], [x[3] for x in rows]) if len(rows) > 2 else None
    return {"rows": rows, "spearman": rho}


def _row(cells: list) -> str:
    return "| " + " | ".join(str(c) for c in cells) + " |"


def _code(labels) -> str:
    return ", ".join(f"`{u}`" for u in labels)


def markdown(r: dict, source: str) -> str:
    main = [f for f in r["fields"] if ordinary(f)]
    later = sorted(main[1:], key=lambda f: -f["borrowed"])  # the first has nothing earlier to borrow
    pull = sorted(main, key=lambda f: -f["pulled_by_mathboxes_per_theorem"])
    by_name = {f["field"]: f for f in main}
    pictures = [by_name[n] for n in ("Algebra", "Geometry", "Graph theory") if n in by_name]
    choice = sorted(main, key=lambda f: -f["reach"]["choice"])
    none = [f["field"] for f in main if f["reach"]["choice"] == 0]
    top = r["most_used"][0]
    both = r.get("against_mathlib") or {"rows": [], "spearman": None}
    rows = sorted(both["rows"], key=lambda x: -x[2])
    agree = (
        [
            f"- **The same in Mathlib.** Across {len(rows)} fields in both libraries, borrowing here and "
            f"in Mathlib rank alike (Spearman {both['spearman']}): {rows[0][0]} borrows most in set.mm "
            f"({rows[0][2]}%; Mathlib {rows[0][3]}%) and {rows[-1][0]} least ({rows[-1][2]}%; Mathlib "
            f"{rows[-1][3]}%)."
        ]
        if rows
        else []
    )
    out = [
        "# What each proof uses: Metamath's set.mm",
        "",
        f"*Generated by `python -m semagram metamath` from {source}, read as text; do not edit by hand. "
        "set.mm is public domain (CC0); only counts and labels are copied here.*",
        "",
        f"**{r['theorems']:,} theorems** in {len(r['fields'])} fields, built on {r['axioms']} axioms and "
        f"{r['definitions']:,} definitions. The median proof has {r['median_steps']:g} steps and names "
        f"{r['median_uses']:g} earlier statements. Metamath proofs name every statement they use, so "
        "the uses below are exact, not guessed from tactic names.",
        "",
        "## What it says",
        "",
        f"- **A few tools do most of the work.** {r['for_half']:,} of the {r['distinct_used']:,} statements "
        f"ever used take half of all {r['uses']:,} uses, and {r['for_80_percent']:,} take 80%. "
        f"`{top[0]}` ({top[1]}) is used in {top[2]}% of proofs.",
        "- **Borrowing.** Leaving out logic and set theory, "
        + ", ".join(f"{f['field']} ({f['borrowed']}%)" for f in later[:3])
        + " borrow most: that share of their uses are other fields' results, most of them from "
        f"{later[0]['lenders'][0][0]}. "
        + " and ".join(f"{f['field']} ({f['borrowed']}%)" for f in later[-2:])
        + f" borrow least. {main[0]['field']} comes first, so it has nothing to borrow from.",
        *agree,
        "- **What travels.** The mathboxes come after every field, so their uses compare fields fairly. "
        "Per theorem of the field, they use "
        + ", ".join(f"{f['field']} {f['pulled_by_mathboxes_per_theorem']} times" for f in pull[:3])
        + f", and {pull[-1]['field']} {pull[-1]['pulled_by_mathboxes_per_theorem']} times. Against "
        "pictures and counting (H2): "
        + ", ".join(f"{f['field']} {f['pulled_by_mathboxes_per_theorem']}" for f in pictures)
        + ".",
        f"- **Choice.** {r['reach']['choice']}% of all theorems depend on the axiom of choice or a weaker "
        f"form of it. Outside set theory, most in {choice[0]['field']} ({choice[0]['reach']['choice']}%) "
        f"and {choice[1]['field']} ({choice[1]['reach']['choice']}%); "
        f"none in {', '.join(none) or 'no field'}. "
        f"Completeness of the reals reaches {r['reach']['completeness']}% of all theorems, infinity "
        f"{r['reach']['infinity']}%, regularity {r['reach']['regularity']}%.",
        f"- **Assumed, not proved.** The mathboxes state {len(r['mathbox_axioms'])} axioms of their own: "
        "alternative axiom systems, and a few results taken as given, such as `ax-flt`. "
        f"{r['reach']['mathbox axioms']}% of all theorems rest on one.",
        "",
        "## Fields",
        "",
        "Borrowed: the share of a field's uses, outside logic and set theory, that are another field's "
        "results. Choice, completeness: the share of its theorems that depend on that axiom.",
        "",
        _row(
            [
                "field",
                "theorems",
                "median steps",
                "borrowed",
                "mostly from",
                "choice",
                "completeness",
                "most used",
            ]
        ),
        _row(["---", "---:", "---:", "---:", "---", "---:", "---:", "---"]),
    ]
    for f in r["fields"]:
        lender = f["lenders"][0] if f["lenders"] else None
        out.append(
            _row(
                [
                    f["field"] + (" (foundation)" if f["foundation"] else ""),
                    f"{f['theorems']:,}",
                    f"{f['median_steps']:g}",
                    "" if f["foundation"] else f"{f['borrowed']}%",
                    f"{lender[0]} {lender[1]}%" if lender and not f["foundation"] else "",
                    f"{f['reach']['choice']}%",
                    f"{f['reach']['completeness']}%",
                    _code(u for u, _ in f["top_tools"]),
                ]
            )
        )
    out += [
        "",
        "## Borrowing between fields",
        "",
        "The largest flows of uses from one field's proofs to another field's results, as a share of the "
        "first field's uses outside logic and set theory.",
        "",
        _row(["field", "uses results of", "uses", "share"]),
        _row(["---", "---", "---:", "---:"]),
        *(_row([a, b, f"{c:,}", f"{s}%"]) for a, b, c, s in r["flows"]),
        "",
    ]
    if rows:
        out += [
            "### Beside Mathlib",
            "",
            "Mathlib's share is from the [atlas](README.md): lemmas a field cites from other top-level "
            "folders, foundations such as `Data` and `Order` included, where set.mm's leaves logic and "
            f"set theory out. Spearman's rank correlation: {both['spearman']}.",
            "",
            _row(["field", "Mathlib folder", "borrowed in set.mm", "borrowed in Mathlib"]),
            _row(["---", "---", "---:", "---:"]),
            *(_row([a, f"`{b}`", f"{x}%", f"{y}%"]) for a, b, x, y in rows),
            "",
        ]
    out += [
        "## What travels",
        "",
        "Uses of a field's results by later fields, per theorem of the field. A field near the top of the "
        "file has more later fields to be used by; the mathboxes come after all of them.",
        "",
        _row(["field", "theorems", "used by later fields", "used by the mathboxes"]),
        _row(["---", "---:", "---:", "---:"]),
        *(
            _row(
                [
                    f["field"],
                    f"{f['theorems']:,}",
                    f["exported_per_theorem"],
                    f["pulled_by_mathboxes_per_theorem"],
                ]
            )
            for f in pull
        ),
        "",
        "## The most used statements",
        "",
        _row(["statement", "field", "used in"]),
        _row(["---", "---", "---:"]),
        *(_row([f"`{u}`", f, f"{s}%"]) for u, f, s in r["most_used"]),
        "",
    ]
    return "\n".join(out)


def write(mm: Path, source: str) -> dict:
    r = build(read(mm.read_text(encoding="utf-8")))
    out = paths.root() / "atlas"
    if (out / "atlas.json").is_file():
        atlas_fields = dict(json.loads((out / "atlas.json").read_text(encoding="utf-8"))["fields"])
        r["against_mathlib"] = against_mathlib(r, atlas_fields)
    paths.write_atomic(out / "metamath.md", markdown(r, source))
    paths.write_atomic(out / "metamath.json", json.dumps(r, ensure_ascii=False, indent=1) + "\n")
    return r
