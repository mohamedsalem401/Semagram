"""The tool atlas: which tools each field of mathematics uses, read from Mathlib's published proofs.

Mathlib's source is read as text, never built or run. `python -m semagram atlas` reads a checkout
(by default the git-ignored `.semagram/corpus/mathlib4`) and writes `atlas/README.md` and
`atlas/atlas.json`:

- a field is a top-level folder of `Mathlib/` (Algebra, Analysis, NumberTheory, ...);
- a tool is a tactic (`ring`, `linarith`, `induction`, ...) or a lemma that a proof cites;
- each tactic carries one tag from the semagram vocabulary (`TACTIC_TAGS`, assigned by hand);
- each proof method of `semagrams/` has signatures: the tactics and lemmas that show it is used.

The counts are of proofs: a proof that uses `simp` five times counts once for `simp`. Lemma
citations are resolved by name, through the namespaces a file opens; dot notation (`h.trans`)
is not resolved, so lemma counts are lower bounds.
"""

from __future__ import annotations

import json
import re
import subprocess
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from pathlib import Path

from . import paths

NOT_FIELDS = {"Tactic", "Lean", "Util", "Mathport", "Deprecated", "Testing", "Std", "Init", "Control"}

TACTIC_TAGS: dict[str, str] = {}
for _tag, _names in {
    "logical": (
        "intro intros rintro exact exacts apply refine refine' constructor use exists existsi left right "
        "cases cases' rcases obtain by_cases by_contra by_contra! contrapose contrapose! push_neg exfalso "
        "contradiction absurd tauto induction induction' split_ifs specialize suffices change rfl symm "
        "subst congr congr! ext funext choose lift generalize revert assumption trivial aesop calc "
        "filter_upwards"
    ),
    "algebraic": (
        "rw rwa erw nth_rw nth_rewrite simp_rw ring ring_nf noncomm_ring field_simp abel abel_nf group "
        "linear_combination module conv rw_mod_cast"
    ),
    "computational": (
        "simp simp_all dsimp simpa norm_num decide omega lia grind simp_arith norm_cast push_cast "
        "exact_mod_cast unfold delta"
    ),
    "analytic": "linarith nlinarith positivity gcongr bound continuity fun_prop measurability mono polyrith",
    "combinatorial": "interval_cases fin_cases",
}.items():
    for _name in _names.split():
        TACTIC_TAGS[_name] = _tag

# Names too generic to say which lemma is meant: they are also tactics, fields or local names.
GENERIC = {
    "eq",
    "refl",
    "trans",
    "symm",
    "rfl",
    "id",
    "mk",
    "ext",
    "left",
    "right",
    "elim",
    "rec",
    "cases",
    "induction",
}

# The proof methods of `semagrams/`, and what shows each one in a Mathlib proof.
METHOD_SIGNS: dict[str, tuple[str, ...]] = {
    "induction": ("induction", "induction'", "Nat.le_induction", "Finset.induction_on", "Nat.rec"),
    "strong-induction": ("Nat.strong_induction_on", "Nat.strongRecOn", "Nat.case_strong_induction_on"),
    "contradiction": ("by_contra", "by_contra!", "exfalso", "absurd", "contradiction"),
    "contraposition": ("contrapose", "contrapose!", "not_imp_not", "mt"),
    "counterexample": ("not_forall", "not_forall_of_exists_not"),
    "case-analysis": ("by_cases", "split_ifs", "interval_cases", "fin_cases", "rcases", "cases", "cases'"),
    "infinite-descent": ("Nat.find", "Nat.find_min", "WellFounded.min", "WellFounded.fix"),
    "invariant": ("Function.iterate_succ", "Function.Commute.iterate_left", "Function.iterate_fixed"),
    "double-counting": (
        "Finset.sum_comm",
        "Finset.card_eq_sum_card_fiberwise",
        "Finset.sum_product",
        "Finset.card_sigma",
        "Finset.sum_sigma",
    ),
    "pigeonhole": (
        "Finset.exists_ne_map_eq_of_card_lt_of_maps_to",
        "Fintype.exists_ne_map_eq_of_card_lt",
        "Finite.exists_ne_map_eq_of_infinite",
    ),
    "telescoping": ("Finset.sum_range_sub", "Finset.sum_range_succ_sub_sum", "Finset.prod_range_div"),
}

# Comments, docstrings and attributes (`@[simp, trans]`, `attribute [simp] f`) are not tools.
COMMENT_RE = re.compile(r"/-.*?-/|--[^\n]*|@\[[^\]]*\]|^[ \t]*attribute[ \t]*\[[^\]]*\][^\n]*", re.S | re.M)
# A name being defined is not a name being used: `have h :=`, a structure field `left := ...`.
ASSIGN_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*\s*:=")
# A name, Unicode included (h₁, α); never the tail of dot notation such as `h₁.trans` or `(f x).symm`.
TOKEN_RE = re.compile(r"(?<![\w.'])[^\W\d][\w'!?]*(?:\.[^\W\d][\w'!?]*)*")
DECL_RE = re.compile(
    r"^[ \t]*(?:(?:private|protected|noncomputable|nonrec|unsafe|partial)\s+)*"
    r"(theorem|lemma|def|instance|abbrev|structure|class|inductive)\s+([^\s:(\[{]+)",
    re.M,
)
SCOPE_RE = re.compile(r"^(namespace|section|end|open)\b[ \t]*([^\n]*)", re.M)


@dataclass
class Decl:
    kind: str
    name: str  # the full name, namespaces included
    body: str  # the text after the name, up to the next declaration
    opens: tuple[str, ...]  # namespaces in scope: the current ones and the opened ones


@dataclass
class FieldStats:
    files: int = 0
    theorems: int = 0
    tactic_proofs: int = 0
    tactics: Counter = field(default_factory=Counter)  # tactic -> proofs that use it
    methods: Counter = field(default_factory=Counter)  # method -> proofs that use it
    cites: Counter = field(default_factory=Counter)  # home field of a cited lemma -> citations


def strip_comments(text: str) -> str:
    return COMMENT_RE.sub(" ", text)


def declarations(text: str) -> list[Decl]:
    """The declarations of one file, with the namespaces in scope at each."""
    text = strip_comments(text)
    events = sorted(
        [(m.start(), "decl", m) for m in DECL_RE.finditer(text)]
        + [(m.start(), "scope", m) for m in SCOPE_RE.finditer(text)],
        key=lambda e: e[0],
    )
    stack: list[str | None] = []  # a namespace name, or None for a section
    opened: list[str] = []
    out: list[Decl] = []
    decl_starts = [m.start() for m in DECL_RE.finditer(text)] + [len(text)]
    i_decl = 0
    for _, kind, m in events:
        if kind == "scope":
            word, rest = m.group(1), m.group(2).split()
            if word == "namespace" and rest:
                stack.append(rest[0])
            elif word == "section":
                stack.append(None)
            elif word == "end" and stack:
                stack.pop()
            elif word == "open":
                opened.extend(w for w in rest if w[:1].isupper() and w not in ("in", "scoped"))
            continue
        prefix = ".".join(s for s in stack if s)
        name = m.group(2)
        full = (
            f"{prefix}.{name}" if prefix and not name.startswith("_root_.") else name.removeprefix("_root_.")
        )
        end = decl_starts[i_decl + 1]
        i_decl += 1
        scopes = []
        parts = prefix.split(".") if prefix else []
        for k in range(len(parts), 0, -1):
            scopes.append(".".join(parts[:k]))
        out.append(Decl(m.group(1), full, text[m.end() : end], tuple(scopes + opened)))
    return out


def fields_of(mathlib: Path) -> dict[str, list[Path]]:
    out: dict[str, list[Path]] = defaultdict(list)
    for p in sorted(mathlib.rglob("*.lean")):
        rel = p.relative_to(mathlib).parts
        if len(rel) > 1 and rel[0] not in NOT_FIELDS:
            out[rel[0]].append(p)
    return dict(out)


def _signs_by_token() -> dict[str, set[str]]:
    """A token that signals a method: the full signature name, and its last part when distinctive."""
    out: dict[str, set[str]] = defaultdict(set)
    for method, signs in METHOD_SIGNS.items():
        for s in signs:
            out[s].add(method)
            last = s.rsplit(".", 1)[-1]
            if "." in s and "_" in last:
                out[last].add(method)
    return out


def build(mathlib: Path) -> dict:
    """Read every field's proofs and count tactics, methods and cited lemmas."""
    by_field = fields_of(mathlib)
    parsed: dict[str, list[list[Decl]]] = {}
    home: dict[str, str] = {}  # theorem full name -> field
    for f, files in by_field.items():
        parsed[f] = []
        for p in files:
            decls = declarations(p.read_text(encoding="utf-8", errors="replace"))
            parsed[f].append(decls)
            for d in decls:
                if d.kind in ("theorem", "lemma"):
                    home.setdefault(d.name, f)
    signs = _signs_by_token()
    stats: dict[str, FieldStats] = {}
    lemma_fields: dict[str, Counter] = defaultdict(Counter)  # lemma -> field -> citing proofs
    for f, files in parsed.items():
        st = stats[f] = FieldStats(files=len(files))
        for decls in files:
            for d in decls:
                if d.kind not in ("theorem", "lemma"):
                    continue
                st.theorems += 1
                tokens = set(TOKEN_RE.findall(ASSIGN_RE.sub(" ", d.body)))
                if "by" in tokens:
                    st.tactic_proofs += 1
                st.tactics.update(t for t in tokens if t in TACTIC_TAGS)
                st.methods.update({m for t in tokens for m in signs.get(t, ())})
                cited = set()
                for t in tokens:
                    if t in TACTIC_TAGS or t in GENERIC or not any(c.islower() for c in t):
                        continue
                    target = (
                        t if t in home else next((f"{s}.{t}" for s in d.opens if f"{s}.{t}" in home), None)
                    )
                    if target and target != d.name:
                        cited.add(target)
                for c in cited:
                    lemma_fields[c][f] += 1
                    st.cites[home[c]] += 1
    return summarize(stats, lemma_fields, home)


def _share(n: int, total: int) -> float:
    return round(100 * n / total, 1) if total else 0.0


def summarize(stats: dict[str, FieldStats], lemma_fields: dict[str, Counter], home: dict[str, str]) -> dict:
    total = FieldStats()
    for st in stats.values():
        total.theorems += st.theorems
        total.tactic_proofs += st.tactic_proofs
        total.tactics.update(st.tactics)
        total.methods.update(st.methods)
    fields = {}
    for f, st in sorted(stats.items(), key=lambda kv: -kv[1].theorems):
        if st.theorems < 50:
            continue
        uses = sum(st.tactics.values())
        ranked = st.tactics.most_common()
        cover = 0
        need = 0
        for _, n in ranked:
            if cover >= 0.8 * uses:
                break
            cover += n
            need += 1
        tag_uses = Counter()
        for t, n in st.tactics.items():
            tag_uses[TACTIC_TAGS[t]] += n
        lift = {
            t: round((n / st.theorems) / (total.tactics[t] / total.theorems), 2)
            for t, n in st.tactics.items()
            if n >= 20 and total.tactics[t]
        }
        own = st.cites.get(f, 0)
        cites = sum(st.cites.values())
        fields[f] = {
            "files": st.files,
            "theorems": st.theorems,
            "tactic_proofs": _share(st.tactic_proofs, st.theorems),
            "top_tactics": [[t, _share(n, st.theorems)] for t, n in ranked[:12]],
            "tactics_for_80_percent": need,
            "distinctive": sorted(([t, x] for t, x in lift.items() if x >= 2.5), key=lambda kv: -kv[1])[:6],
            "tags": {tag: _share(n, uses) for tag, n in tag_uses.most_common()},
            "methods": {m: _share(n, st.theorems) for m, n in st.methods.most_common()},
            "cites_own_field": _share(own, cites),
            "cites_from": [[g, _share(n, cites)] for g, n in st.cites.most_common(6) if g != f][:5],
        }
    names = list(fields)
    top10 = [{t for t, _ in fields[f]["top_tactics"][:10]} for f in names]
    everywhere = sorted(set.intersection(*top10)) if top10 else []
    spread = {}
    for t in total.tactics:
        reach = sum(1 for f in names if stats[f].tactics[t] >= 0.01 * stats[f].theorems)
        spread[t] = reach
    by_tag: dict[str, list[int]] = defaultdict(list)
    for t, reach in spread.items():
        by_tag[TACTIC_TAGS[t]].append(reach)
    travellers = sorted(
        (
            (lemma, len([g for g in fs if g != home[lemma]]), home[lemma], sum(fs.values()))
            for lemma, fs in lemma_fields.items()
        ),
        key=lambda x: (-x[1], -x[3]),
    )[:40]
    return {
        "theorems": total.theorems,
        "fields": fields,
        "top_tactics": [[t, _share(n, total.theorems)] for t, n in total.tactics.most_common(25)],
        "in_every_top_ten": everywhere,
        "tag_reach": {
            tag: {"tactics": len(r), "mean_fields": round(sum(r) / len(r), 1), "of": len(names)}
            for tag, r in sorted(by_tag.items())
        },
        "methods": {m: _share(n, total.theorems) for m, n in total.methods.most_common()},
        "travellers": [{"lemma": a, "fields": b, "home": c, "citing_proofs": d} for a, b, c, d in travellers],
        "tactic_tags": TACTIC_TAGS,
        "method_signs": {m: list(s) for m, s in METHOD_SIGNS.items()},
    }


def _row(cells: list) -> str:
    return "| " + " | ".join(str(c) for c in cells) + " |"


def markdown(a: dict) -> str:
    f = a["fields"]
    lines = [
        "# The tool atlas",
        "",
        "*Generated by `python -m semagram atlas` from Mathlib's source, read as text; do not edit by hand.*",
        f"*Mathlib commit `{a.get('mathlib_commit', '?')}` ({a.get('mathlib_date', '?')}).*",
        "",
        f"**{a['theorems']:,} theorems** in **{len(f)} fields** (the top-level folders of `Mathlib/`). "
        "A tool is a tactic or a cited lemma. "
        "Percentages are of a field's theorems, unless a column says otherwise.",
        "",
        "## What it says",
        "",
    ]
    needs = sorted(x["tactics_for_80_percent"] for x in f.values())
    mid = needs[len(needs) // 2] if needs else 0
    common = ", ".join(f"`{t}`" for t in a["in_every_top_ten"])
    lines += [
        f"- **A few tools do most of the work.** In the median field, {mid} tactics make up 80% of all "
        f"tactic uses. These are in the top ten of every field: {common}.",
    ]
    reach = a["tag_reach"]
    order = sorted(reach.items(), key=lambda kv: -kv[1]["mean_fields"])
    of = next(iter(reach.values()))["of"] if reach else 0
    lines += [
        f"- **How far each kind of tactic travels.** Mean number of fields (of {of}) in which a tactic "
        "of the tag appears in at least 1% of proofs: "
        + ", ".join(f"{t} {r['mean_fields']} ({r['tactics']} tactics)" for t, r in order)
        + ".",
    ]
    own = sorted(f.items(), key=lambda kv: kv[1]["cites_own_field"])
    if own:
        (lo, x_lo), (hi, x_hi) = own[0], own[-1]
        lines += [
            "- **Fields lean on each other.** The share of cited lemmas that come from the field itself runs "
            f"from {x_lo['cites_own_field']}% ({lo}) to {x_hi['cites_own_field']}% ({hi}).",
        ]
    lines += [
        "",
        "## Fields",
        "",
        _row(["Field", "Theorems", "By tactics", "Tactics for 80%", "Top tactics", "Distinctive (lift)"]),
    ]
    lines.append(_row(["---"] * 6))
    for name, x in f.items():
        lines.append(
            _row(
                [
                    name,
                    f"{x['theorems']:,}",
                    f"{x['tactic_proofs']}%",
                    x["tactics_for_80_percent"],
                    ", ".join(f"`{t}` {p}%" for t, p in x["top_tactics"][:6]),
                    ", ".join(f"`{t}` ×{v}" for t, v in x["distinctive"]) or "—",
                ]
            )
        )
    tags = sorted({t for x in f.values() for t in x["tags"]})
    lines += ["", "## Kinds of tactic, by field", "", "Share of each field's tactic uses, by tag.", ""]
    lines += [_row(["Field", *tags]), _row(["---"] * (len(tags) + 1))]
    lines += [_row([n, *(f"{x['tags'].get(t, 0)}%" for t in tags)]) for n, x in f.items()]
    methods = list(a["methods"])
    lines += [
        "",
        "## Proof methods, by field",
        "",
        "Share of each field's theorems whose proof shows the method's signature "
        "(see `method_signs` in atlas.json).",
        "",
    ]
    lines += [_row(["Field", *methods]), _row(["---"] * (len(methods) + 1))]
    lines += [_row([n, *(f"{x['methods'].get(m, 0)}%" for m in methods)]) for n, x in f.items()]
    lines += [
        "",
        "## Where each field's lemmas come from",
        "",
        _row(["Field", "From itself", "Then from"]),
        _row(["---"] * 3),
    ]
    lines += [
        _row([n, f"{x['cites_own_field']}%", ", ".join(f"{g} {p}%" for g, p in x["cites_from"])])
        for n, x in f.items()
    ]
    lines += [
        "",
        "## Lemmas that travel furthest",
        "",
        _row(["Lemma", "Fields citing it", "Home", "Citing proofs"]),
        _row(["---"] * 4),
    ]
    lines += [
        _row([f"`{t['lemma']}`", t["fields"], t["home"], f"{t['citing_proofs']:,}"])
        for t in a["travellers"][:25]
    ]
    lines += [
        "",
        "## How it is counted",
        "",
        "- Each tactic's tag is assigned by hand in `semagram/atlas.py` (`TACTIC_TAGS`).",
        "- A lemma citation is a name in a proof that resolves to a Mathlib theorem, directly or through "
        "the namespaces the file opens. Dot notation (`h.trans`) is not resolved, so lemma counts are "
        "lower bounds.",
        "- Comments and docstrings are removed before counting. Folders of tactics and infrastructure "
        f"({', '.join(sorted(NOT_FIELDS))}) are not fields. Fields with fewer than 50 theorems are left out.",
        "- Mathlib is © its authors, Apache-2.0. Only counts are published here.",
        "",
    ]
    return "\n".join(lines)


def write(mathlib: Path, out: Path | None = None) -> dict:
    a = build(mathlib)
    repo = mathlib.parent
    try:
        log = subprocess.run(
            ["git", "-C", str(repo), "log", "-1", "--format=%H %cs"],
            capture_output=True,
            text=True,
            check=True,
        ).stdout.split()
        a["mathlib_commit"], a["mathlib_date"] = log[0][:12], log[1]
    except (subprocess.CalledProcessError, FileNotFoundError, IndexError):
        pass
    out = out or paths.root() / "atlas"
    paths.write_atomic(out / "atlas.json", json.dumps(a, indent=1, ensure_ascii=False) + "\n")
    paths.write_atomic(out / "README.md", markdown(a))
    return a
