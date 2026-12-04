"""Lean research projects outside Mathlib, read as text.

Large formalisation projects build on Mathlib in repositories of their own: Fermat's Last Theorem,
the polynomial Freiman-Ruzsa conjecture, Carleson's theorem and others. `python -m semagram
projects` reads shallow clones of them under the git-ignored `.semagram/corpus/lean-projects/`
(all Apache-2.0), never builds or runs them, and writes `atlas/projects.md` and
`atlas/projects.json`. It counts the way the atlas counts Mathlib, so the two compare:

- a theorem is a `theorem` or `lemma` declaration, and it is still open while its body says `sorry`;
- a tactic counts once for each theorem that uses it, and carries the atlas's tag; automation is the
  computational and analytic share of tagged uses;
- a cited lemma is resolved by name, through the namespaces a file opens: first among the project's
  own theorems, then among Mathlib's, whose field is the top folder the lemma lives in.

Files under a folder named `Generated` were written by programs, not people, and are read apart.
"""

from __future__ import annotations

import json
import re
import statistics
import subprocess
from collections import Counter, defaultdict
from pathlib import Path

from . import atlas, paths

AUTOMATION = ("computational", "analytic")
LICENSE = "Apache-2.0"
GAP = 5.0  # points of automation within which a project counts as following Mathlib (H11)
MIN_THEOREMS = 100  # a project or part needs this many theorems for a row
EXCLUDE = {".lake", "lake-packages", "blueprint", "blueprint-verso", "scripts", "examples", "docs", "test"}
GENERATED = re.compile(r"(?:^|/)generated/", re.I)

# Each clone's folder, the repository it came from, and what it formalises.
PROJECTS = {
    "FLT": ("ImperialCollegeLondon/FLT", "Fermat's Last Theorem"),
    "pfr": ("teorth/pfr", "The polynomial Freiman-Ruzsa conjecture"),
    "carleson": ("fpvandoorn/carleson", "Carleson's theorem"),
    "PrimeNumberTheoremAnd": ("AlexKontorovich/PrimeNumberTheoremAnd", "The prime number theorem and more"),
    "sphere-eversion": ("leanprover-community/sphere-eversion", "Sphere eversion"),
    "flt-regular": ("leanprover-community/flt-regular", "Fermat's Last Theorem for regular primes"),
    "equational_theories": ("teorth/equational_theories", "Implications between equational laws of magmas"),
    "analysis": ("teorth/analysis", "Tao's Analysis I, with its exercises"),
    "con-nf": ("leanprover-community/con-nf", "The consistency of Quine's New Foundations"),
    "brownian-motion": ("RemyDegenne/brownian-motion", "Brownian motion"),
    "cam-combi": ("YaelDillies/cam-combi", "Cambridge combinatorics courses"),
    "seymour": ("Ivan-Sergeyev/seymour", "Seymour's decomposition of regular matroids"),
    "infinity-cosmos": ("emilyriehl/infinity-cosmos", "Infinity-cosmoi"),
    "Sphere-Packing-Lean": ("thefundamentaltheor3m/Sphere-Packing-Lean", "Sphere packing in dimension 8"),
}


def corpus() -> Path:
    return paths.root() / ".semagram" / "corpus" / "lean-projects"


def lean_files(folder: Path) -> list[Path]:
    """The project's own Lean files: not its build folder, blueprint, scripts, examples or tests."""
    out = []
    for p in sorted(folder.rglob("*.lean")):
        dirs = p.relative_to(folder).parts[:-1]
        if not any(d in EXCLUDE or d.lower().endswith("test") or d.lower() == "tests" for d in dirs):
            out.append(p)
    return out


def read_theorems(text: str) -> list[dict]:
    """Each theorem of one file: its name, tactics, whether it is still open, and the names it uses."""
    out = []
    for d in atlas.declarations(text):
        if d.kind not in ("theorem", "lemma"):
            continue
        words = set(atlas.TOKEN_RE.findall(atlas.ASSIGN_RE.sub(" ", d.body)))
        out.append(
            {
                "name": d.name,
                "tactics": sorted(t for t in words if t in atlas.TACTIC_TAGS),
                "open": "sorry" in words,
                "words": words,
                "opens": d.opens,
            }
        )
    return out


def resolve(word: str, opens: tuple[str, ...], names) -> str | None:
    """The full name a word cites among `names`, as the atlas resolves Mathlib's citations."""
    if word in atlas.TACTIC_TAGS or word in atlas.GENERIC or not any(c.islower() for c in word):
        return None
    if word in names:
        return word
    return next((f"{s}.{word}" for s in opens if f"{s}.{word}" in names), None)


def automation(theorem_tactics: list[list[str]]) -> float | None:
    tags = [atlas.TACTIC_TAGS[t] for ts in theorem_tactics for t in ts]
    return round(100 * sum(g in AUTOMATION for g in tags) / len(tags), 1) if tags else None


def median_tactics(theorem_tactics: list[list[str]]) -> float:
    """The median number of distinct tactics a theorem uses (0 for a term-mode proof)."""
    m = statistics.median(len(ts) for ts in theorem_tactics) if theorem_tactics else 0
    return int(m) if m == int(m) else m


def read_mathlib(mathlib: Path) -> dict:
    """Mathlib's theorems by field: where each lives, and each field's automation."""
    home: dict[str, str] = {}
    tactics: dict[str, list[list[str]]] = defaultdict(list)
    for f, files in atlas.fields_of(mathlib).items():
        for p in files:
            for t in read_theorems(p.read_text(encoding="utf-8", errors="replace")):
                home.setdefault(t["name"], f)
                tactics[f].append(t["tactics"])
    every = [ts for f in tactics.values() for ts in f]
    return {
        "home": home,
        "theorems": len(every),
        "automation": automation(every),
        "median_tactics": median_tactics(every),
        "fields": {f: automation(ts) for f, ts in tactics.items()},
    }


def profile(theorems: list[dict], home: dict[str, str]) -> dict:
    """One project, or one part of it: what its proofs use and what they cite."""
    own = {t["name"] for t in theorems}
    uses: Counter = Counter(x for t in theorems for x in t["tactics"])
    cites_own, cites_mathlib = 0, Counter()
    for t in theorems:
        cited_own, cited_ml = set(), set()
        for w in t["words"]:
            target = resolve(w, t["opens"], own)
            if target and target != t["name"]:
                cited_own.add(target)
            elif target is None and (ml := resolve(w, t["opens"], home)):
                cited_ml.add(ml)
        cites_own += len(cited_own)
        cites_mathlib.update(home[c] for c in cited_ml)
    n_ml = sum(cites_mathlib.values())
    tactic_lists = [t["tactics"] for t in theorems]
    return {
        "theorems": len(theorems),
        "open": atlas._share(sum(t["open"] for t in theorems), len(theorems)),
        "median_tactics": median_tactics(tactic_lists),
        "automation": automation(tactic_lists),
        "top_tactics": [[x, atlas._share(k, len(theorems))] for x, k in uses.most_common(5)],
        "cites_mathlib": atlas._share(n_ml, n_ml + cites_own),
        "mathlib_fields": [[f, atlas._share(k, n_ml)] for f, k in cites_mathlib.most_common(4)],
    }


def describe(folder: Path) -> tuple[str, str]:
    head = subprocess.run(
        ["git", "-C", str(folder), "log", "-1", "--format=%h %cs"], capture_output=True, text=True
    ).stdout.split()
    return (head[0], head[1]) if len(head) == 2 else ("", "")


def read_project(folder: Path) -> dict[str, list[dict]]:
    """A project's theorems, split into those people wrote and those programs generated."""
    parts: dict[str, list[dict]] = {"written": [], "generated": []}
    for p in lean_files(folder):
        rel = p.relative_to(folder).as_posix()
        part = "generated" if GENERATED.search(rel) else "written"
        parts[part] += read_theorems(p.read_text(encoding="utf-8", errors="replace"))
    return parts


def build(base: Path, mathlib: dict) -> dict:
    rows = []
    by_people: list[dict] = []  # every theorem people wrote, across projects
    read = 0
    small: list[str] = []  # projects read whose people-written part is too small for a row
    for name, (repo, title) in PROJECTS.items():
        folder = base / name
        if not folder.is_dir():
            continue
        commit, date = describe(folder)
        read += 1
        for part, theorems in read_project(folder).items():
            if part == "written":
                by_people += theorems
                if len(theorems) < MIN_THEOREMS:
                    small.append(name)
            if len(theorems) < MIN_THEOREMS:
                continue
            p = profile(theorems, mathlib["home"])
            field = p["mathlib_fields"][0][0] if p["mathlib_fields"] else None
            ref = mathlib["fields"].get(field) if field else None
            p.update(
                {
                    "project": name if part == "written" else f"{name} (generated)",
                    "repo": repo,
                    "title": title,
                    "commit": commit,
                    "date": date,
                    "generated": part == "generated",
                    "field": field,
                    "field_automation": ref,
                    "gap": (
                        round(p["automation"] - ref, 1)
                        if ref is not None and p["automation"] is not None
                        else None
                    ),
                }
            )
            rows.append(p)
    written = [r for r in rows if not r["generated"] and r["gap"] is not None]
    off = [r["project"] for r in written if abs(r["gap"]) > GAP]
    return {
        "projects": rows,
        "theorems": sum(r["theorems"] for r in rows),
        "by_people": {
            "projects": read,
            "theorems": len(by_people),
            "open": sum(t["open"] for t in by_people),
            "automation": automation([t["tactics"] for t in by_people]),
            "median_tactics": median_tactics([t["tactics"] for t in by_people]),
            "too_small": small,
        },
        "mathlib": {k: mathlib[k] for k in ("theorems", "automation", "median_tactics", "fields")},
        "h11": {
            "projects": len(written),
            "off": off,
            "within": len(written) - len(off),
            "verdict": "refuted" if len(off) * 3 > len(written) else "supported",
        },
        "license": LICENSE,
    }


def _row(cells: list) -> str:
    return "| " + " | ".join(str(c) for c in cells) + " |"


def _pct(x: float | None) -> str:
    return "" if x is None else f"{x}%"


def markdown(r: dict) -> str:
    ml, h, bp = r["mathlib"], r["h11"], r["by_people"]
    out = [
        "# Lean research projects outside Mathlib",
        "",
        "*Generated by `python -m semagram projects` from shallow clones of each project (all "
        f"{r['license']}), read as text and never built; do not edit by hand. Only counts and the names of "
        "tactics and fields are shown.*",
        "",
        f"{bp['projects']} projects, {bp['theorems']:,} theorems written by people, {bp['open']:,} of them "
        f"still open (`sorry`); automation {bp['automation']}%, median {bp['median_tactics']} distinct "
        f"tactics a proof. Mathlib, read the same way: {ml['theorems']:,} theorems, automation "
        f"{ml['automation']}%, median {ml['median_tactics']}."
        + (
            f" Counted but without a row, under {MIN_THEOREMS} theorems: {', '.join(bp['too_small'])}."
            if bp["too_small"]
            else ""
        ),
        "",
        _row(["project", "formalises", "at", "theorems", "open", "median tactics", "automation", "page"]),
        _row(["---", "---", "---", "---:", "---:", "---:", "---:", "---"]),
    ]
    for p in r["projects"]:
        link = f"https://github.com/{p['repo']}"
        out.append(
            _row(
                [
                    p["project"],
                    p["title"],
                    f"{p['commit']} ({p['date']})",
                    f"{p['theorems']:,}",
                    _pct(p["open"]),
                    p["median_tactics"],
                    _pct(p["automation"]),
                    f"[{p['repo']}]({link})",
                ]
            )
        )
    out += [
        "",
        "## What they borrow from Mathlib",
        "",
        "Of the lemmas each project's proofs cite by name, the share that are Mathlib's rather than the "
        "project's own, and the Mathlib fields they come from.",
        "",
        _row(["project", "cites Mathlib", "Mathlib fields cited most"]),
        _row(["---", "---:", "---"]),
        *(
            _row(
                [
                    p["project"],
                    _pct(p["cites_mathlib"]),
                    ", ".join(f"{f} {s}%" for f, s in p["mathlib_fields"]),
                ]
            )
            for p in r["projects"]
        ),
        "",
        "## Automation against the Mathlib field each builds on",
        "",
        f"Hypothesis H11 in [loop/hypotheses.json](../loop/hypotheses.json): within Lean, a project leans on "
        f"automation as much as the Mathlib field it cites most, within {GAP:g} points.",
        "",
        _row(["project", "automation", "Mathlib field cited most", "its automation", "gap", "top tactics"]),
        _row(["---", "---:", "---", "---:", "---:", "---"]),
        *(
            _row(
                [
                    p["project"],
                    _pct(p["automation"]),
                    p["field"] or "",
                    _pct(p["field_automation"]),
                    "" if p["gap"] is None else f"{p['gap']:+}",
                    ", ".join(f"`{t}` {s}%" for t, s in p["top_tactics"][:3]),
                ]
            )
            for p in r["projects"]
        ),
        "",
        f"{h['within']} of {h['projects']} projects written by people are within {GAP:g} points"
        + (f"; outside: {', '.join(h['off'])}." if h["off"] else ".")
        + f" By the test written before the count, H11 is {h['verdict']}.",
        "",
    ]
    return "\n".join(out)


def write(base: Path | None = None, mathlib: Path | None = None, root: Path | None = None) -> dict:
    root = root or paths.root()
    base = base or corpus()
    mathlib = mathlib or root / ".semagram" / "corpus" / "mathlib4" / "Mathlib"
    r = build(base, read_mathlib(mathlib))
    paths.write_atomic(root / "atlas" / "projects.md", markdown(r))
    paths.write_atomic(root / "atlas" / "projects.json", json.dumps(r, ensure_ascii=False, indent=1) + "\n")
    return r
