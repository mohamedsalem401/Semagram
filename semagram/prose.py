"""Proofs in prose: ProofWiki's proofs read as text, beside the formal libraries.

`python -m semagram prose` reads the NaturalProofs dataset (Welleck et al., NeurIPS 2021; Zenodo
record 4902289): ProofWiki's theorems, proofs and definitions (CC BY-SA 4.0) and the Stacks
project's (GFDL 1.2). It writes `atlas/prose.md` and `atlas/prose.json`:

- fields: each ProofWiki result's categories, matched by keyword to one field;
- methods: the atlas's eleven proof methods, found by the words a proof uses ("by induction",
  "Proof by Contradiction", "pigeonhole"), beside how often Mathlib's proofs use them;
- borrowing: a ProofWiki proof links each result it uses, so the share of a field's uses that come
  from another field is exact, as in set.mm, and is set beside Mathlib's;
- the most used results: the statements the proofs link most.

Only counts and the titles of results are published, with the licences above.
"""

from __future__ import annotations

import json
import re
import statistics
from collections import Counter
from pathlib import Path

from . import papers, paths

SOURCE = "NaturalProofs (Welleck et al., 2021), Zenodo record 4902289"
LICENSES = {"ProofWiki": "CC BY-SA 4.0", "Stacks": "GFDL 1.2"}
TOP = 15

# A category names a field when it contains one of these words; the first rule that matches wins,
# so narrow fields come before the broad ones that share their words.
FIELD_RULES: list[tuple[str, str]] = [
    (
        "Analysis",
        r"\bodes?\b|differential equation|primitives? (of|involving)|^primitives$|laplace transform|"
        r"calculus of variations|infinite product|summation",
    ),
    ("Category theory", r"categor(y|ies)\b(?! of)|functor|natural transformation"),
    (
        "Logic",
        r"\blogic|truth table|propositional|predicate|tautolog|implication|conjunction|disjunction|"
        r"negation|biconditional|syllogism|natural deduction|proof system|recursive function|turing|computab|"
        r"formal language|semantics|\burm\b|^rule of",
    ),
    ("Probability", r"probabilit|random|expectation|variance|covariance|stochastic|martingale|distribution$"),
    (
        "Measure theory",
        r"measure theory|\bmeasures?\b(?! of central)|sigma-algebra|lebesgue|integrable|"
        r"borel (sigma|set|measure)",
    ),
    (
        "Order theory",
        r"order theory|orderings?\b|ordered (set|space|tuple|structure)|order (isomorphism|"
        r"embedding|topology|categor)|lattice|suprem|infim|well-founded|zorn|way below|directed set|"
        r"galois connection|join and meet|max and min|upper bound|lower bound",
    ),
    (
        "Linear algebra",
        r"linear|matri|vector|determinant|eigen|inner product|hilbert space|hilbert sequence|"
        r"banach|\bnorms?\b|normed vector|norm theory",
    ),
    (
        "Topology",
        r"topolog|compact|connected|hausdorff|\bmetric|open set|closed set|closure|interior|"
        r"boundar|neighborhood|neighbourhood|separab|separation axiom|dense|homeomorph|continuous mapping|"
        r"product space|lindelöf|lindelof|t[0-5] space|uniform space|open ball|filter|distance|\bspaces?$",
    ),
    (
        "Combinatorics",
        r"combinator|binomial|factorial|stirling|partition|counting|pigeonhole|graph|"
        r"\btrees?\b|tree theory|matroid|catalan|bell number|derangement|generating function",
    ),
    (
        "Group theory",
        r"group|coset|sylow|permutation|semigroup|monoid|homomorphism|isomorphism|"
        r"automorphism|conjugacy|conjugate (element|subgroup)|representation",
    ),
    (
        "Ring and field theory",
        r"\brings?\b|subring|ideal|integral domain|field theory|field extension|"
        r"\bfields?\b|subfield|polynomial|module|\balgebras\b|commutative algebra|unity|division ring|galois|"
        r"euclidean domain",
    ),
    (
        "Algebra",
        r"^algebra$|abstract algebra|commutativ|associativ|distributiv|identity element|"
        r"inverse element|idempoten|cancellab|algebraic structure|operations?$",
    ),
    (
        "Number theory",
        r"number theory|prime|divis|divisor|integer|congruen|modulo|diophantine|gcd|"
        r"greatest common|lowest common|coprime|fibonacci|lucas|perfect number|square number|cube number|"
        r"triangular number|polygonal|digit|repunit|palindrom|factori[sz]ation|totient|p-adic|"
        r"continued fraction|pell|pythagorean triple|sums of squares|golden mean|"
        r"(?<!real )(?<!complex )numbers$",
    ),
    (
        "Set theory",
        r"\bsets?\b|subset|union|intersection|complement|power set|cartesian product|"
        r"empty set|mapping|injection|surjection|bijection|relation|equivalence|ordinal|cardinal|"
        r"class theory|axiom of choice|zfc?\b|universe|transfinite|well-ordering|singleton|restriction|"
        r"indexed famil|projection",
    ),
    (
        "Geometry",
        r"geometr|triangle|circle|polygon|angle|euclid|conic|ellipse|parabola|hyperbola|"
        r"polyhedr|sphere|tangent line|quadrilateral|parallelogram|rectangle|square|cone|cylinder|cycloid|"
        r"area|volume",
    ),
    (
        "Analysis",
        r"analysis|calculus|derivative|differentia|integral|limit|series|sequence|converg|"
        r"continu|real number|complex number|complex|\breal\b|function$|sine|cosine|tangent|secant|cosecant|"
        r"cotangent|trigonometr|hyperbolic|exponential|logarithm|gamma|zeta|bessel|fourier|transform|"
        r"inequalit|mean value|power series|harmonic|real interval|floor|ceiling|absolute value|reciprocal|"
        r"power|euler's number|formulas for pi",
    ),
]
FIELD_RES = [(name, re.compile(pat, re.I)) for name, pat in FIELD_RULES]
# ProofWiki fields beside Mathlib's top-level folders (the atlas) and set.mm's parts.
MATHLIB = {
    "Number theory": "NumberTheory",
    "Combinatorics": "Combinatorics",
    "Group theory": "GroupTheory",
    "Ring and field theory": "RingTheory",
    "Algebra": "Algebra",
    "Linear algebra": "LinearAlgebra",
    "Topology": "Topology",
    "Analysis": "Analysis",
    "Geometry": "Geometry",
    "Order theory": "Order",
    "Set theory": "SetTheory",
    "Logic": "Logic",
    "Category theory": "CategoryTheory",
    "Measure theory": "MeasureTheory",
    "Probability": "Probability",
}

# The atlas's eleven methods (semagram/atlas.py), as a proof in words names them.
METHODS: dict[str, str] = {
    "induction": r"(?<!strong )(?<!complete )(?<!second principle of mathematical )\binduction\b|"
    r"\binductive (hypothesis|step)\b|\binduction hypothesis\b|\bbase case\b",
    "strong-induction": r"\bstrong induction\b|\bcomplete induction\b|"
    r"second principle of mathematical induction",
    "contradiction": r"\bcontradict(ion|s|ed|ing|ory)?\b|\breductio ad absurdum\b|\babsurd(ity)?\b",
    "contraposition": r"\bcontraposi(tive|tion)\b|\brule of transposition\b|\bmodus tollendo tollens\b",
    "counterexample": r"\bcounter-?examples?\b",
    "case-analysis": r"\bcase \(?\d+\)?|\bcase \([a-z]\)|=+\s*case\b|"
    r"\bin (either|each|both|all|every) cases?\b|\bin (this|the (first|second|third|other)) case\b|"
    r"\bthe case where\b|\bcases to consider\b|"
    r"\bproof by cases\b|\bcase analysis\b|\b(two|three|four|five|several) cases\b",
    "infinite-descent": r"\binfinite descent\b|\bmethod of descent\b|\bwell-ordering principle\b|"
    r"\b(smallest|least|minimal) counter-?example\b",
    "invariant": r"\b(is|remains|stays) (an )?invariant\b|\bmonovariant\b|"
    r"\binvariant under (the )?(move|step|operation)",
    "double-counting": r"\bdouble counting\b|\bcount(ed|ing)?\b.{0,40}\btwo (different )?ways\b|"
    r"\b(interchang|exchang|chang|revers|swap)(e|es|ed|ing) (of )?the order of (summation|integration)\b|"
    r"\bfubini\b|\bhandshake lemma\b",
    "telescoping": r"\btelescop(e|es|ing|ic)\b",
    "pigeonhole": r"\bpigeon-?hole\b",
}
METHOD_RES = {m: re.compile(p, re.I) for m, p in METHODS.items()}
LINK = re.compile(r"\[\[(?:[^\]|]*\|)?([^\]]*)\]\]")
MATH = re.compile(r"\$[^$]*\$")


def corpus() -> Path:
    return paths.state() / "corpus" / "naturalproofs"


def field_of(categories: list[str]) -> str | None:
    """The field most of a result's categories name; ties go to the earlier category."""
    votes: Counter[str] = Counter()
    first: dict[str, int] = {}
    for i, c in enumerate(categories):
        c = c.removeprefix("Definitions/")
        for name, rx in FIELD_RES:
            if rx.search(c):
                votes[name] += 1
                first.setdefault(name, i)
                break
    if not votes:
        return None
    return max(votes, key=lambda f: (votes[f], -first[f]))


def proof_text(lines: list[str]) -> str:
    """A proof's words: links keep their shown text; formulas are dropped."""
    text = "\n".join(lines)
    return MATH.sub(" ", LINK.sub(lambda m: m.group(1), text))


def methods_in(text: str, refs: list[str] = ()) -> list[str]:
    """The atlas's methods a proof names, in its words or in the titles of the pages it links."""
    hay = text + "\n" + "\n".join(refs)
    return sorted(m for m, rx in METHOD_RES.items() if rx.search(hay))


def _share(part: float, whole: float) -> float:
    return round(100 * part / whole, 1) if whole else 0.0


def _needed(c: Counter, frac: float) -> int:
    total, run = sum(c.values()), 0
    for i, (_, n) in enumerate(c.most_common(), 1):
        run += n
        if run >= frac * total:
            return i
    return len(c)


def read(data: dict) -> dict:
    """Results (theorems, definitions, others) by id, with fields; each proof's methods and uses."""
    ds = data["dataset"]
    items = {x["id"]: x for kind in ("theorems", "definitions", "others") for x in ds.get(kind, [])}
    fields = {i: field_of(x.get("categories", [])) for i, x in items.items()}
    proofs = []
    for t in ds["theorems"]:
        for p in t.get("proofs", []):
            refs = p.get("refs", [])
            proofs.append(
                {
                    "theorem": t["id"],
                    "field": fields[t["id"]],
                    "words": len(proof_text(p.get("contents", [])).split()),
                    "methods": methods_in(proof_text(p.get("contents", [])), refs),
                    "uses": sorted({r for r in p.get("ref_ids", []) if r in items}),  # a link once per proof
                }
            )
    return {"items": items, "fields": fields, "proofs": proofs}


def method_shares(proofs: list[dict]) -> dict[str, float]:
    n = len(proofs)
    c = Counter(m for p in proofs for m in p["methods"])
    return {m: _share(c[m], n) for m in METHODS}


def build(db: dict, stacks: dict | None = None, atlas: dict | None = None, mm: dict | None = None) -> dict:
    items, fields, proofs = db["items"], db["fields"], db["proofs"]
    theorems = [i for i, x in items.items() if x["type"] == "theorem"]
    proved = {p["theorem"] for p in proofs}
    by_field: dict[str, list[dict]] = {}
    for p in proofs:
        by_field.setdefault(p["field"] or "No field", []).append(p)

    uses: Counter[int] = Counter()
    rows = []
    for name, ps in sorted(by_field.items(), key=lambda kv: -len(kv[1])):
        own = borrowed = 0
        lenders: Counter[str] = Counter()
        for p in ps:
            for u in p["uses"]:
                if items[u]["type"] != "theorem":
                    continue
                uses[u] += 1
                q = fields[u]
                if q is None or p["field"] is None:
                    continue
                if q == p["field"]:
                    own += 1
                else:
                    borrowed += 1
                    lenders[q] += 1
        rows.append(
            {
                "field": name,
                "theorems": sum(1 for i in theorems if (fields[i] or "No field") == name),
                "proofs": len(ps),
                "median_words": statistics.median(p["words"] for p in ps),
                "uses": own + borrowed,
                "borrowed": _share(borrowed, own + borrowed) if name != "No field" else None,
                "lenders": [[q, _share(c, own + borrowed)] for q, c in lenders.most_common(3)],
                "methods": method_shares(ps),
            }
        )
    r = {
        "source": SOURCE,
        "licenses": LICENSES,
        "theorems": len(theorems),
        "with_proof": len(proved),
        "proofs": len(proofs),
        "definitions": sum(1 for x in items.values() if x["type"] == "definition"),
        "with_field": _share(sum(1 for i in theorems if fields[i]), len(theorems)),
        "median_words": statistics.median(p["words"] for p in proofs) if proofs else 0,
        "median_uses": statistics.median(len(p["uses"]) for p in proofs) if proofs else 0,
        "methods": method_shares(proofs),
        "fields": rows,
        "theorem_uses": sum(uses.values()),
        "for_half": _needed(uses, 0.5),
        "most_used": [
            [items[u]["title"], fields[u], _share(c, len(proofs))] for u, c in uses.most_common(TOP)
        ],
    }
    if stacks:
        sp = stacks["proofs"]
        r["stacks"] = {
            "theorems": sum(1 for x in stacks["items"].values() if x["type"] == "theorem"),
            "proofs": len(sp),
            "median_words": statistics.median(p["words"] for p in sp) if sp else 0,
            "methods": method_shares(sp),
        }
    r["against"] = compare(r, atlas, mm)
    return r


def compare(r: dict, atlas: dict | None, mm: dict | None) -> dict:
    """Borrowing and methods here beside Mathlib's (the atlas) and set.mm's."""
    out: dict = {}
    mine = {f["field"]: f for f in r["fields"]}
    if atlas:
        rows = [
            [name, folder, mine[name]["borrowed"], round(100 - atlas["fields"][folder]["cites_own_field"], 1)]
            for name, folder in MATHLIB.items()
            if name in mine and folder in atlas["fields"] and mine[name]["borrowed"] is not None
        ]
        out["borrowing_mathlib"] = {
            "rows": rows,
            "spearman": papers.spearman([x[2] for x in rows], [x[3] for x in rows])
            if len(rows) > 3
            else None,
        }
        ms = list(METHODS)
        out["methods_mathlib"] = {
            "rows": [[m, r["methods"][m], atlas["methods"].get(m, 0.0)] for m in ms],
            "spearman": papers.spearman(
                [r["methods"][m] for m in ms], [atlas["methods"].get(m, 0.0) for m in ms]
            ),
        }
    if mm:
        theirs = {f["field"]: f["borrowed"] for f in mm["fields"]}
        pairs = [
            (a, b)
            for a, b in (
                ("Number theory", "Number theory"),
                ("Topology", "Topology"),
                ("Analysis", "Analysis"),
                ("Geometry", "Geometry"),
                ("Order theory", "Order theory"),
                ("Category theory", "Category theory"),
                ("Linear algebra", "Linear algebra"),
                ("Combinatorics", "Graph theory"),
            )
            if a in mine and b in theirs and mine[a]["borrowed"] is not None
        ]
        rows = [[a, b, mine[a]["borrowed"], theirs[b]] for a, b in pairs]
        out["borrowing_setmm"] = {
            "rows": rows,
            "spearman": papers.spearman([x[2] for x in rows], [x[3] for x in rows])
            if len(rows) > 3
            else None,
        }
    return out


def _row(cells: list) -> str:
    return "| " + " | ".join(str(c) for c in cells) + " |"


def _pct(x: float | None) -> str:
    return "" if x is None else f"{x}%"


def markdown(r: dict) -> str:
    main = [f for f in r["fields"] if f["field"] != "No field"]
    ag = r["against"]
    bm, mm_, me = ag.get("borrowing_mathlib"), ag.get("borrowing_setmm"), ag.get("methods_mathlib")
    out = [
        "# Proofs in prose",
        "",
        f"*Generated by `python -m semagram prose` from {r['source']}: ProofWiki "
        f"({r['licenses']['ProofWiki']}) and the Stacks project ({r['licenses']['Stacks']}); do not edit "
        "by hand. Only counts and the titles of results are shown.*",
        "",
        f"**{r['theorems']:,} ProofWiki theorems**, {r['with_proof']:,} of them with {r['proofs']:,} proofs, "
        f"and {r['definitions']:,} definitions. The median proof has {r['median_words']:g} words and links "
        f"{r['median_uses']:g} results. A proof links each result it uses, so the uses below are exact, as "
        f"in set.mm. Categories place {r['with_field']}% of the theorems in a field.",
        "",
    ]
    if bm and bm["spearman"] is not None:
        out.append(
            f"- **Borrowing** between fields ranks with Mathlib's at Spearman {bm['spearman']} over "
            f"{len(bm['rows'])} fields"
            + (
                f", and with set.mm's at {mm_['spearman']} over {len(mm_['rows'])}."
                if mm_ and mm_["spearman"] is not None
                else "."
            )
        )
    if me:
        out.append(
            f"- **Methods**: the eleven methods the atlas counts rank in prose as in Mathlib's tactic proofs "
            f"at Spearman {me['spearman']}."
        )
    out.append(
        f"- **{r['for_half']:,} results** take half of the {r['theorem_uses']:,} links from proofs to "
        "theorems."
    )
    out += [
        "",
        "## Methods",
        "",
        "The share of proofs that name each method in words, against the share of Mathlib's tactic "
        "proofs that use its tactics (the atlas). Prose names its method; a tactic proof shows it.",
        "",
        _row(["method", "ProofWiki", "Stacks", "Mathlib"]),
        _row(["---", "---:", "---:", "---:"]),
    ]
    st = r.get("stacks", {}).get("methods", {})
    mrow = {x[0]: x[2] for x in me["rows"]} if me else {}
    for m in sorted(METHODS, key=lambda m: -r["methods"][m]):
        out.append(_row([m, _pct(r["methods"][m]), _pct(st.get(m)), _pct(mrow.get(m))]))
    if "stacks" in r:
        s = r["stacks"]
        out += [
            "",
            f"The Stacks project, for comparison: {s['theorems']:,} results of research algebraic geometry, "
            f"{s['proofs']:,} proofs, median {s['median_words']:g} words.",
        ]
    out += [
        "",
        "## Fields",
        "",
        "Borrowed: the share of a field's links to theorems that go to another field.",
        "",
        _row(["field", "theorems", "proofs", "median words", "borrowed", "lends most", "top methods"]),
        _row(["---", "---:", "---:", "---:", "---:", "---", "---"]),
    ]
    for f in main:
        top = sorted(((v, m) for m, v in f["methods"].items() if v), reverse=True)[:3]
        out.append(
            _row(
                [
                    f["field"],
                    f"{f['theorems']:,}",
                    f"{f['proofs']:,}",
                    f"{f['median_words']:g}",
                    _pct(f["borrowed"]),
                    ", ".join(f"{q} {s}%" for q, s in f["lenders"][:2]),
                    ", ".join(f"{m} {v}%" for v, m in top),
                ]
            )
        )
    nf = next((f for f in r["fields"] if f["field"] == "No field"), None)
    if nf:
        out += ["", f"{nf['theorems']:,} theorems have no category that names a field."]
    if bm and bm["rows"]:
        out += [
            "",
            "## Borrowing beside Mathlib",
            "",
            _row(["field", "Mathlib folder", "ProofWiki", "Mathlib"]),
            _row(["---", "---", "---:", "---:"]),
            *(_row([a, f"`{b}`", _pct(x), _pct(y)]) for a, b, x, y in bm["rows"]),
        ]
    out += [
        "",
        "## Most used",
        "",
        "The theorems ProofWiki's proofs link most, with the share of proofs that link each.",
        "",
        _row(["result", "field", "proofs"]),
        _row(["---", "---", "---:"]),
        *(_row([t, f or "", _pct(s)]) for t, f, s in r["most_used"]),
        "",
    ]
    return "\n".join(out)


def load(path: Path) -> dict:
    return read(json.loads(path.read_text(encoding="utf-8")))


def write(folder: Path | None = None, root: Path | None = None) -> dict:
    folder = folder or corpus()
    root = root or paths.root()
    db = load(folder / "naturalproofs_proofwiki.json")
    st_path = folder / "naturalproofs_stacks.json"
    stacks = load(st_path) if st_path.is_file() else None

    def _j(name: str) -> dict | None:
        p = root / "atlas" / name
        return json.loads(p.read_text(encoding="utf-8")) if p.is_file() else None

    r = build(db, stacks, _j("atlas.json"), _j("metamath.json"))
    paths.write_atomic(root / "atlas" / "prose.md", markdown(r))
    paths.write_atomic(root / "atlas" / "prose.json", json.dumps(r, ensure_ascii=False, indent=1) + "\n")
    return r
