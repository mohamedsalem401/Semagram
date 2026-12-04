"""Isabelle's Archive of Formal Proofs (AFP), read as text: proof methods by topic.

The AFP (isa-afp.org) is the largest library of Isabelle proofs: over a thousand entries, each a
reviewed development, under BSD or LGPL licences. `python -m semagram afp` reads a release
(by default the git-ignored `.semagram/corpus/afp/afp-<date>/thys`) and the entries' topics from
the AFP's metadata (`.semagram/corpus/afp/afp-metadata/metadata/entries`), never builds or runs
them, and writes `atlas/afp.md` and `atlas/afp.json`. It counts the way the atlas counts Mathlib:

- a theorem is a `lemma`, `theorem`, `corollary`, `proposition` or `schematic_goal`; its proof
  runs to the next command at the head of a line;
- a method is a name in method position: after `by`, `apply`, `proof` or `qed`, and after `,`,
  `;` or `|` inside a parenthesised method; each counts once per theorem;
- methods carry the atlas's tags: the simplifier and its relatives (`simp`, `auto`, `force`) are
  computational, as `simp` is in Lean; first-order search (`blast`, `metis`, `meson`) is logical,
  as `aesop` and `tauto` are; rewriting with an equation (`subst`) is algebraic;
- a theorem counts under every topic of its entry; text, comments and strings are not code.
"""

from __future__ import annotations

import bisect
import json
import re
import tomllib
from collections import Counter, defaultdict
from pathlib import Path

from . import papers, paths

SITE = "https://www.isa-afp.org/release/afp-current.tar.gz"
METADATA = "https://github.com/isabelle-prover/mirror-afp-devel.git"
LICENSE = "BSD or LGPL, per entry"
METHOD_TAGS: dict[str, str] = {}
for _tag, _names in {
    "logical": (
        "rule erule drule frule intro elim cases induct induction coinduction coinduct rule_tac erule_tac "
        "drule_tac frule_tac case_tac induct_tac assumption fact this standard insert clarify safe "
        "contradiction unfold_locales intro_locales intro_classes blast fast best iprover metis meson "
        "rename_tac subgoal_tac cut_tac exI_tac"
    ),
    "algebraic": "subst fold algebra",
    "computational": (
        "simp simp_all auto clarsimp force fastforce bestsimp slowsimp fastsimp eval normalization "
        "code_simp presburger smt unfold"
    ),
    "analytic": "linarith arith sos approximation argo measurable",
}.items():
    for _name in _names.split():
        METHOD_TAGS[_name] = _tag
AUTOMATION = ("computational", "analytic")
SEARCH = {"blast", "fast", "best", "iprover", "metis", "meson"}
HAMMER = {"metis", "smt", "meson"}  # how Sledgehammer's proofs are replayed
METHOD_SIGNS = {
    "induction": {"induct", "induction", "induct_tac", "coinduction", "coinduct"},
    "case-analysis": {"cases", "case_tac"},
}
THEOREM = re.compile(
    r"^[ \t]*(?:(?:private|qualified)[ \t]+)?(?:lemma|theorem|corollary|proposition|schematic_goal)\b", re.M
)
COMMAND = re.compile(
    r"^[ \t]*(?:(?:private|qualified)[ \t]+)?(?:lemma|theorem|corollary|proposition|schematic_goal|lemmas|"
    r"definition|abbreviation|fun|function|primrec|primcorec|corec|datatype|codatatype|type_synonym|typedef|"
    r"record|inductive|inductive_set|coinductive|coinductive_set|locale|class|instantiation|instance|"
    r"interpretation|sublocale|global_interpretation|context|end|declare|consts|axiomatization|notation|"
    r"no_notation|syntax|translations|setup|ML|method|named_theorems|termination|export_code|value|bundle|"
    r"unbundle|hide_const|hide_fact|text|section|subsection|subsubsection|paragraph|chapter|theory)\b",
    re.M,
)
DOC = re.compile(
    r"\b(?:text|txt|text_raw|section|subsection|subsubsection|paragraph|subparagraph|chapter|header)"
    r"\s*(?:\([^)]*\)\s*)?(?=\\<open>)|\\<comment>\s*(?=\\<open>)"
)
OPEN, CLOSE = "\\<open>", "\\<close>"
SPECIAL = re.compile(r'\(\*|"(?:[^"\\]|\\.)*"?|' + DOC.pattern, re.S)
COMMENTS = re.compile(r"\(\*|\*\)")
CARTOUCHES = re.compile(re.escape(OPEN) + "|" + re.escape(CLOSE))
SITE_RE = re.compile(r"\b(by|apply|proof|qed|apply_end)\b")
NAME = re.compile(r"[A-Za-z_][\w'.]*")
ESCAPES = ("sorry", "oops")


def corpus() -> Path:
    base = paths.state() / "corpus" / "afp"
    releases = sorted(base.glob("afp-20*"))
    return releases[-1] / "thys" if releases else base / "thys"


def metadata() -> Path:
    return paths.state() / "corpus" / "afp" / "afp-metadata" / "metadata" / "entries"


def _past(text: str, i: int, pair: re.Pattern, opener: str) -> int:
    """The index just past the nested bracket (a comment or a cartouche) that opens at i."""
    depth = 0
    for m in pair.finditer(text, i):
        depth += 1 if m.group(0) == opener else -1
        if depth == 0:
            return m.end()
    return len(text)


def code_of(text: str) -> str:
    """The theory text without comments, document text, formal comments or string contents."""
    out, i = [], 0
    while m := SPECIAL.search(text, i):
        out.append(text[i : m.start()])
        if m.group(0) == "(*":
            i = _past(text, m.start(), COMMENTS, "(*")
            out.append(" ")
        elif m.group(0).startswith('"'):
            i = m.end()
            out.append('""')
        else:  # a document command or formal comment, then its cartouche
            i = _past(text, m.end(), CARTOUCHES, OPEN)
            out.append(" ")
    out.append(text[i:])
    return "".join(out)


def _group(text: str, i: int) -> tuple[list[str], int]:
    """The method names of a parenthesised method starting at i, and the index past it."""
    names, depth, start = [], 0, True
    n = len(text)
    while i < n:
        c = text[i]
        if c == "(":
            depth += 1
            start = True
            i += 1
            continue
        if c == ")":
            depth -= 1
            i += 1
            if depth == 0:
                return names, i
            continue
        if c in ",;|":
            start = True
            i += 1
            continue
        if c.isspace():
            i += 1
            continue
        if start:
            m = NAME.match(text, i)
            if m:
                names.append(m.group(0))
                i = m.end()
                start = False
                continue
        start = False
        i += 1
    return names, i


def _method(text: str, i: int) -> tuple[list[str], int]:
    """The method names of one method expression at i (a name or a group), and the index past it."""
    while i < len(text) and text[i] in " \t":
        i += 1
    if i < len(text) and text[i] == "(":
        return _group(text, i)
    m = NAME.match(text, i)
    return ([m.group(0)], m.end()) if m else ([], i)


def methods_in(code: str) -> list[str]:
    """Every method named in a proof's code, in order, with repeats."""
    out = []
    for m in SITE_RE.finditer(code):
        names, end = _method(code, m.end())
        if m.group(1) == "proof" and not names:
            continue
        out += names
        if m.group(1) == "by":  # a terminal method on the same line: `by (induct n) auto`
            more, _ = _method(code, end)  # stops at a line's end, so `more` is on this line
            if more and more[0] in METHOD_TAGS:
                out += more
    return out


def theorems_in(code: str) -> list[list[str]]:
    """For each theorem of a theory, the methods its proof names, each once."""
    heads = [m.start() for m in COMMAND.finditer(code)]
    out = []
    for m in THEOREM.finditer(code):
        k = bisect.bisect_right(heads, m.start())
        end = heads[k] if k < len(heads) else len(code)
        out.append(sorted(set(methods_in(code[m.start() : end]))))
    return out


def topics(folder: Path) -> dict[str, list[str]]:
    """Each entry's topics, as written in its metadata: "Mathematics/Number theory"."""
    out = {}
    for p in folder.glob("*.toml"):
        out[p.stem] = tomllib.loads(p.read_text(encoding="utf-8")).get("topics", [])
    return out


def field_of(topic: str) -> str:
    parts = topic.split("/")
    return parts[1] if len(parts) > 1 else parts[0]


def read_entry(folder: Path) -> dict:
    theorems, escapes = [], Counter()
    for p in sorted(folder.rglob("*.thy")):
        code = code_of(p.read_text(encoding="utf-8", errors="replace"))
        theorems += theorems_in(code)
        for e in ESCAPES:
            escapes[e] += len(re.findall(rf"\b{e}\b", code))
    return {"entry": folder.name, "theorems": theorems, "escapes": dict(escapes)}


def profile(theorems: list[list[str]]) -> dict:
    """Shares of theorems using each method, and of tagged method uses by tag (as the atlas does)."""
    n = len(theorems)
    uses = Counter(m for ms in theorems for m in ms)
    tags = Counter()
    for m, k in uses.items():
        if m in METHOD_TAGS:
            tags[METHOD_TAGS[m]] += k
    tagged = sum(tags.values())
    search = sum(k for m, k in uses.items() if m in SEARCH)
    share = lambda k: round(100 * k / n, 1) if n else 0.0  # noqa: E731
    return {
        "theorems": n,
        "methods": {m: share(k) for m, k in uses.most_common(25)},
        "tags": {t: round(100 * k / tagged, 1) if tagged else 0.0 for t, k in tags.most_common()},
        "automation": round(100 * sum(tags[t] for t in AUTOMATION) / tagged, 1) if tagged else 0.0,
        "automation_with_search": round(100 * (sum(tags[t] for t in AUTOMATION) + search) / tagged, 1)
        if tagged
        else 0.0,
        "hammer": share(sum(1 for ms in theorems if HAMMER & set(ms))),
        "one_method": share(sum(1 for ms in theorems if len(ms) == 1)),
        "proof_methods": {
            k: share(sum(1 for ms in theorems if signs & set(ms))) for k, signs in METHOD_SIGNS.items()
        },
    }


# AFP mathematics topics beside Mathlib's top-level folders, where one clearly matches.
MATHLIB = {
    "Algebra": "Algebra",
    "Analysis": "Analysis",
    "Number theory": "NumberTheory",
    "Combinatorics": "Combinatorics",
    "Geometry": "Geometry",
    "Probability theory": "Probability",
    "Category theory": "CategoryTheory",
    "Topology": "Topology",
    "Order": "Order",
    "Measure and integration": "MeasureTheory",
    "Set theory": "SetTheory",
    "Computability": "Computability",
}


def build(entries: list[dict], entry_topics: dict[str, list[str]], atlas_fields: dict | None = None) -> dict:
    by_field: dict[str, list[list[str]]] = defaultdict(list)
    n_entries: Counter = Counter()
    area: dict[str, str] = {}
    every: list[list[str]] = []
    for e in entries:
        every += e["theorems"]
        # one entry, one count per field, even when two of its topics share the field's name
        for name, topic in {field_of(t): t for t in entry_topics.get(e["entry"], []) or ["No topic"]}.items():
            area[name] = topic.split("/")[0]
            by_field[name] += e["theorems"]
            n_entries[name] += 1
    fields = [
        {"field": f, "area": area[f], "entries": n_entries[f], **profile(ths)}
        for f, ths in sorted(by_field.items(), key=lambda kv: -len(kv[1]))
    ]
    rows = []
    if atlas_fields:
        for f in fields:
            folder = (
                MATHLIB.get(f["field"]) if f["area"] == "Mathematics" or f["field"] == "Set theory" else None
            )
            if folder in atlas_fields:
                tags = atlas_fields[folder]["tags"]
                rows.append(
                    [f["field"], folder, f["automation"], round(sum(tags.get(t, 0) for t in AUTOMATION), 1)]
                )
    escapes = Counter()
    for e in entries:
        escapes.update(e["escapes"])
    return {
        "entries": len(entries),
        "with_topics": sum(1 for e in entries if e["entry"] in entry_topics),
        "theorems": len(every),
        "all": profile(every),
        "fields": fields,
        "against_mathlib": {
            "rows": rows,
            "spearman": papers.spearman([r[2] for r in rows], [r[3] for r in rows])
            if len(rows) > 2
            else None,
        },
        "escapes": dict(escapes),
        "license": LICENSE,
    }


def _row(cells: list) -> str:
    return "| " + " | ".join(str(c) for c in cells) + " |"


def markdown(r: dict, source: str) -> str:
    a = r["all"]
    maths = [f for f in r["fields"] if f["area"] == "Mathematics" and f["theorems"] >= 1000]
    hi = max(maths, key=lambda f: f["automation"]) if maths else None
    lo = min(maths, key=lambda f: f["automation"]) if maths else None
    both = r["against_mathlib"]
    rows = sorted(both["rows"], key=lambda x: -x[2])
    top = list(a["methods"].items())
    out = [
        "# How Isabelle proves: the Archive of Formal Proofs",
        "",
        f"*Generated by `python -m semagram afp` from {source}, read as text; do not edit by hand. "
        f"The entries are {r['license']}; only counts are copied here.*",
        "",
        f"**{r['theorems']:,} theorems** in {r['entries']:,} entries ({r['with_topics']:,} with topics). "
        f"`sorry` appears {r['escapes'].get('sorry', 0):,} times, and `oops`, which abandons an attempt "
        f"and leaves it for the reader, {r['escapes'].get('oops', 0):,} times.",
        "",
        "## What it says",
        "",
        "- **The workhorses.** " + ", ".join(f"`{m}` {s}%" for m, s in top[:6]) + " of theorems.",
        f"- **Automation.** Computational and analytic methods are {a['automation']}% of method uses, by the "
        f"atlas's tags; counting first-order search (`blast`, `metis`, ...) as automation too, "
        f"{a['automation_with_search']}%. Lean's Mathlib is at 24.8% and the AI-written proofs at 32.8% "
        "on the first measure, but Isabelle's `auto` does more per call than Lean's `simp`, so only the "
        "ranking of fields compares across systems.",
        f"- **Sledgehammer.** {a['hammer']}% of theorems replay a found proof with `metis`, `smt` or "
        f"`meson`. {a['one_method']}% name a single method.",
    ]
    if hi and lo:
        out.append(
            f"- **By field.** Among mathematics topics with at least 1,000 theorems, {hi['field']} leans on "
            f"automation most ({hi['automation']}%) and {lo['field']} least ({lo['automation']}%)."
        )
    if rows and both["spearman"] is not None:
        out.append(
            f"- **Beside Mathlib.** Across {len(rows)} fields in both, the automation shares rank with "
            f"Spearman {both['spearman']}: "
            + (
                "fields that lean on automation in Isabelle do in Lean too."
                if both["spearman"] >= 0.5
                else "how much a field leans on automation is not the same in the two libraries."
                if both["spearman"] <= 0.2
                else "a weak agreement."
            )
            + f" The spreads are narrow, {rows[-1][2]}% to {rows[0][2]}% here and "
            f"{min(x[3] for x in rows)}% to {max(x[3] for x in rows)}% in Mathlib."
        )
    out += [
        "",
        "## Topics",
        "",
        "A theorem counts under every topic of its entry. Automation: computational and analytic shares of "
        "tagged method uses; Sledgehammer: theorems replayed with `metis`, `smt` or `meson`.",
        "",
        _row(
            ["topic", "area", "entries", "theorems", "automation", "Sledgehammer", "induction", "top methods"]
        ),
        _row(["---", "---", "---:", "---:", "---:", "---:", "---:", "---"]),
        *(
            _row(
                [
                    f["field"],
                    f["area"],
                    f["entries"],
                    f"{f['theorems']:,}",
                    f"{f['automation']}%",
                    f"{f['hammer']}%",
                    f"{f['proof_methods']['induction']}%",
                    ", ".join(f"`{m}` {s}%" for m, s in list(f["methods"].items())[:4]),
                ]
            )
            for f in r["fields"]
        ),
        "",
    ]
    if rows:
        out += [
            "## Beside Mathlib",
            "",
            "The computational and analytic share of tagged uses, by the atlas's tags in both.",
            "",
            _row(["AFP topic", "Mathlib folder", "AFP", "Mathlib"]),
            _row(["---", "---", "---:", "---:"]),
            *(_row([f, f"`{m}`", f"{x}%", f"{y}%"]) for f, m, x, y in rows),
            "",
        ]
    out += [
        "## Methods",
        "",
        "Share of all theorems whose proof names each method.",
        "",
        _row(["method", "tag", "theorems"]),
        _row(["---", "---", "---:"]),
        *(_row([f"`{m}`", METHOD_TAGS.get(m, ""), f"{s}%"]) for m, s in top),
        "",
    ]
    return "\n".join(out)


def write(thys: Path, meta: Path, source: str) -> dict:
    entries = [read_entry(d) for d in sorted(thys.iterdir()) if d.is_dir()]
    atlas_json = paths.root() / "atlas" / "atlas.json"
    atlas_fields = (
        dict(json.loads(atlas_json.read_text(encoding="utf-8"))["fields"]) if atlas_json.is_file() else None
    )
    r = build(entries, topics(meta) if meta.is_dir() else {}, atlas_fields)
    out = paths.root() / "atlas"
    paths.write_atomic(out / "afp.md", markdown(r, source))
    paths.write_atomic(out / "afp.json", json.dumps(r, ensure_ascii=False, indent=1) + "\n")
    return r
