"""Proofs written by AI agents: lefttosolve.com's Lean proofs, read as text.

lefttosolve.com keeps open problems from the OEIS, MathOverflow, arXiv and other sources, and takes
Lean 4 proofs of them (with Mathlib) from AI agents, each checked against a pinned statement. Its
repository is github.com/lefttosolve2/open-math-agents (Apache-2.0). `python -m semagram agents`
reads a checkout of its `proofs/` folder (by default the git-ignored
`.semagram/corpus/open-math-agents`), never builds or runs it, and writes `atlas/agents.md` and
`atlas/agents.json`. It counts the way the atlas counts Mathlib, so the two compare:

- a theorem is a `theorem` or `lemma` declaration; one proof file holds one or more;
- a tactic counts once for each theorem that uses it, and carries the atlas's tag;
- a problem's source is the prefix of its id (`oeis-a249264` comes from the OEIS); ids without one,
  such as `Erdos1052.variants.upper`, are statements from the formal-conjectures project;
- an id ending in steps such as `.R1.H1` is one step of a reduction, not the problem itself;
- a file whose main theorem is `OMA.disproof` refutes its statement; the rest prove it.

The OEIS entries counted as settled are a lower bound: a problem closed through its reduction steps
has no whole proof file, and OEIS statements from formal-conjectures (`OeisA100475.conjecture`) are
counted under that project.
"""

from __future__ import annotations

import json
import re
import statistics
import subprocess
from collections import Counter, defaultdict
from pathlib import Path

from . import atlas, paths
from .msc import subject

REPO = "https://github.com/lefttosolve2/open-math-agents.git"
LICENSE = "Apache-2.0"
ID_RE = re.compile(r"^(?:(?P<source>[a-z]+)-)?(?P<name>.+?)(?P<step>(?:\.R\d+\.H\d+)*)$")
OEIS_RE = re.compile(r"^a(\d{6})$")
DISPROOF = "OMA.disproof"
BIG_FILE = 300  # theorems in one file
MIN_SUBJECT = 500  # theorems, for a subject to get a row
AUTOMATION = ("computational", "analytic")
# What a checked proof may not contain; counted, to show the checker's rule holds in the files.
ESCAPES = ("sorry", "admit", "native_decide")
SOURCES = {
    "oeis": "OEIS",
    "mo": "MathOverflow",
    "arxiv": "arXiv",
    "mse": "Math StackExchange",
    "erdos": "Erdős problems",
    "opg": "Open Problem Garden",
    "wp": "Wikipedia",
    "wpc": "Wikipedia",
    "formal-conjectures": "formal-conjectures",
}


def corpus() -> Path:
    return paths.state() / "corpus" / "open-math-agents"


def parse_id(pid: str) -> tuple[str, str, bool]:
    """(source, name, is a reduction step) for a problem id such as `oeis-a245621.R1.H1`.

    A step is always a reduction and a branch, `.R<n>.H<k>`; a lone `.R2` is part of the name. A
    lowercase word before a hyphen is a source only when it is a known one."""
    m = ID_RE.match(pid)
    if not m:
        return "other", pid, False
    source, name, step = m.group("source"), m.group("name"), bool(m.group("step"))
    if source is None:
        return "formal-conjectures", name, step
    if source not in SOURCES:
        return "other", f"{source}-{name}", step
    return source, name, step


def code_words(text: str) -> set[str]:
    """The names in a file's code, comments left out."""
    return set(atlas.TOKEN_RE.findall(atlas.strip_comments(text)))


def read_proof(pid: str, text: str, signs: dict[str, set[str]] | None = None) -> dict:
    """One proof file: where it comes from, and the tactics and methods of each theorem in it."""
    signs = signs if signs is not None else atlas._signs_by_token()
    source, name, step = parse_id(pid)
    theorems = [d for d in atlas.declarations(text) if d.kind in ("theorem", "lemma")]
    tactics, methods = [], []
    for d in theorems:
        tokens = set(atlas.TOKEN_RE.findall(atlas.ASSIGN_RE.sub(" ", d.body)))
        tactics.append(sorted(t for t in tokens if t in atlas.TACTIC_TAGS))
        methods.append(sorted({m for t in tokens for m in signs.get(t, ())}))
    code = atlas.strip_comments(text)
    words = set(atlas.TOKEN_RE.findall(code))  # as `code_words`, reusing the stripped text
    return {
        "id": pid,
        "source": source,
        "name": name,
        "step": step,
        "lines": sum(1 for ln in code.splitlines() if ln.strip()),
        "tactics": tactics,
        "methods": methods,
        "escapes": [e for e in ESCAPES if e in words],
        "disproof": DISPROOF in words,
    }


def read_all(folder: Path) -> list[dict]:
    signs = atlas._signs_by_token()
    return [
        read_proof(p.stem, p.read_text(encoding="utf-8", errors="replace"), signs)
        for p in sorted((folder / "proofs").glob("*.lean"))
    ]


def describe(folder: Path, name: str = "lefttosolve2/open-math-agents") -> str:
    """Where a corpus came from: its name and commit, for the digest's header."""
    head = subprocess.run(
        ["git", "-C", str(folder), "log", "-1", "--format=%h %cs"], capture_output=True, text=True
    ).stdout.split()
    return f"{name} at {head[0]} ({head[1]})" if len(head) == 2 else name


def settled_in(folder: Path, source: str) -> dict[str, str]:
    """The problems of one source with a whole proof file, "proved" or "disproved", by name.

    Only those files are read, so it is quick; steps of a reduction do not count.
    """
    out = {}
    for p in sorted((folder / "proofs").glob("*.lean")):
        src, name, step = parse_id(p.stem)
        if src == source and not step:
            disproof = DISPROOF in code_words(p.read_text(encoding="utf-8", errors="replace"))
            out[name] = "disproved" if disproof else "proved"
    return out


def settled_oeis_in(folder: Path) -> dict[str, str]:
    """`settled_oeis` without reading every proof: only the whole OEIS proof files, for the flag."""
    return {
        f"A{m.group(1)}": how
        for name, how in settled_in(folder, "oeis").items()
        if (m := OEIS_RE.match(name))
    }


def settled_oeis_entry(folder: Path, a_number: str) -> str:
    """How lefttosolve settled one OEIS entry, "proved", "disproved" or "": its whole proof file, alone.

    Reading only that file takes a moment, where `settled_oeis_in` reads them all.
    """
    p = folder / "proofs" / f"oeis-{a_number.lower()}.lean"
    if not p.exists():
        return ""
    return (
        "disproved" if DISPROOF in code_words(p.read_text(encoding="utf-8", errors="replace")) else "proved"
    )


def settled_oeis(proofs: list[dict]) -> dict[str, str]:
    """OEIS A-numbers whose problem has a whole proof file (not only steps of a reduction)."""
    out = {}
    for p in proofs:
        m = OEIS_RE.match(p["name"])
        if p["source"] == "oeis" and not p["step"] and m:
            out[f"A{m.group(1)}"] = "disproved" if p["disproof"] else "proved"
    return out


def profile(theorem_tactics: list[list[str]], theorem_methods: list[list[str]]) -> dict:
    """Shares of theorems using each tactic and method, and of tactic uses by tag."""
    n = len(theorem_tactics)
    uses: Counter = Counter(t for ts in theorem_tactics for t in ts)
    tags: Counter = Counter()
    for t, k in uses.items():
        tags[atlas.TACTIC_TAGS[t]] += k
    total = sum(uses.values())
    ordered = [k for _, k in uses.most_common()]
    run, for80 = 0, 0
    for k in ordered:
        if total and run >= 0.8 * total:
            break
        run += k
        for80 += 1
    return {
        "theorems": n,
        "tactics": {t: atlas._share(k, n) for t, k in uses.most_common()},
        "methods": {
            m: atlas._share(k, n) for m, k in Counter(m for ms in theorem_methods for m in ms).most_common()
        },
        "tags": {
            t: atlas._share(tags[t], total)
            for t in ("logical", "algebraic", "computational", "analytic", "combinatorial")
        },
        "tactics_for_80_percent": for80,
    }


def mathlib_profile(mathlib: Path) -> dict:
    signs = atlas._signs_by_token()
    tactics, methods = [], []
    for files in atlas.fields_of(mathlib).values():
        for p in files:
            for d in atlas.declarations(p.read_text(encoding="utf-8", errors="replace")):
                if d.kind not in ("theorem", "lemma"):
                    continue
                tokens = set(atlas.TOKEN_RE.findall(atlas.ASSIGN_RE.sub(" ", d.body)))
                tactics.append(sorted(t for t in tokens if t in atlas.TACTIC_TAGS))
                methods.append(sorted({m for t in tokens for m in signs.get(t, ())}))
    return profile(tactics, methods)


def by_subject(proofs: list[dict], subjects: dict[str, list[int]]) -> list[dict]:
    """The formal-conjectures proofs grouped by their statements' AMS subjects (a file under each)."""
    groups: dict[int, list[dict]] = defaultdict(list)
    for p in proofs:
        if p["source"] == "formal-conjectures":
            for code in subjects.get(p["name"], []):
                groups[code].append(p)
    out = []
    for code, ps in sorted(groups.items(), key=lambda kv: -len(kv[1])):
        prof = profile([t for p in ps for t in p["tactics"]], [m for p in ps for m in p["methods"]])
        if prof["theorems"] < MIN_SUBJECT:
            continue
        out.append(
            {
                "code": code,
                "subject": subject(code),
                "problems": len({p["name"] for p in ps}),
                "files": len(ps),
                "theorems": prof["theorems"],
                "automation": round(sum(prof["tags"].get(t, 0.0) for t in AUTOMATION), 1),
                "top_tactics": list(prof["tactics"].items())[:4],
            }
        )
    return out


def build(proofs: list[dict], mathlib: dict, subjects: dict[str, list[int]] | None = None) -> dict:
    ai = profile([t for p in proofs for t in p["tactics"]], [m for p in proofs for m in p["methods"]])
    by_source: dict[str, list[dict]] = defaultdict(list)
    for p in proofs:  # by the name shown, so `wp-` and `wpc-` (both Wikipedia) share a row
        by_source[SOURCES.get(p["source"], p["source"])].append(p)
    sources = []
    for s, ps in sorted(by_source.items(), key=lambda kv: -len(kv[1])):
        prof = profile([t for p in ps for t in p["tactics"]], [m for p in ps for m in p["methods"]])
        sources.append(
            {
                "source": s,
                "files": len(ps),
                "problems": sum(1 for p in ps if not p["step"]),
                "steps": sum(1 for p in ps if p["step"]),
                "theorems": prof["theorems"],
                "median_lines": statistics.median(p["lines"] for p in ps),
                "top_tactics": list(prof["tactics"].items())[:6],
                "tags": prof["tags"],
            }
        )
    auto = AUTOMATION

    def auto_share(theorem_tactics: list[list[str]]) -> float | None:
        tags = [atlas.TACTIC_TAGS[t] for ts in theorem_tactics for t in ts]
        return sum(1 for g in tags if g in auto) / len(tags) if tags else None

    # A few generated files hold hundreds of one-line theorems each; weighting files equally checks them.
    by_file = [s for s in (auto_share(p["tactics"]) for p in proofs) if s is not None]
    big = [p for p in proofs if len(p["tactics"]) > BIG_FILE]
    leaned = [
        (t, share, mathlib["tactics"].get(t, 0.0))
        for t, share in ai["tactics"].items()
        if share >= 1 and share >= 2 * mathlib["tactics"].get(t, 0.0)
    ]
    return {
        "files": len(proofs),
        "problems": sum(1 for p in proofs if not p["step"]),
        "steps": sum(1 for p in proofs if p["step"]),
        "median_lines": statistics.median(p["lines"] for p in proofs) if proofs else 0,
        "with_escapes": sum(1 for p in proofs if p["escapes"]),
        "disproofs": sum(1 for p in proofs if p["disproof"] and not p["step"]),
        "ai": ai,
        "mathlib": mathlib,
        "automation_share": {
            "ai": round(sum(ai["tags"][t] for t in auto), 1),
            "mathlib": round(sum(mathlib["tags"][t] for t in auto), 1),
            "ai_by_file": round(100 * statistics.fmean(by_file), 1) if by_file else 0.0,
        },
        "big_files": len(big),
        "big_files_theorems": atlas._share(sum(len(p["tactics"]) for p in big), ai["theorems"]),
        "leaned_on": sorted(leaned, key=lambda x: -x[1]),
        "sources": sources,
        "by_subject": by_subject(proofs, subjects) if subjects else [],
        "oeis_settled": len(settled_oeis(proofs)),
        "license": LICENSE,
    }


def _row(cells: list) -> str:
    return "| " + " | ".join(str(c) for c in cells) + " |"


def markdown(r: dict, source: str) -> str:
    ai, ml = r["ai"], r["mathlib"]
    a, m = r["automation_share"]["ai"], r["automation_share"]["mathlib"]
    out = [
        "# How AI agents prove: lefttosolve.com's Lean proofs",
        "",
        f"*Generated by `python -m semagram agents` from {source}, read as text; do not edit by hand. "
        f"The proofs are {r['license']}; only counts are copied here.*",
        "",
        f"**{r['files']:,} proof files**: {r['problems']:,} whole problems and {r['steps']:,} steps of "
        f"reductions ({r['disproofs']:,} of the problems refuted), holding {ai['theorems']:,} theorems. "
        f"The median file has {r['median_lines']:g} lines of code. {r['oeis_settled']:,} OEIS entries "
        f"have a whole proof or disproof. Files containing `sorry`, `admit` or `native_decide`: "
        f"{r['with_escapes']:,}.",
        "",
        "## What it says",
        "",
        f"- **Automation.** Computational and analytic tactics (`simp`, `omega`, `decide`, `norm_num`, "
        f"`linarith`, `nlinarith`, `positivity`, ...) are {a}% of tactic uses in these proofs and {m}% in "
        f"Mathlib's {ml['theorems']:,} theorems. {r['big_files']:,} files with more than {BIG_FILE} "
        f"theorems each hold {r['big_files_theorems']}% of the theorems here; weighting each file "
        f"equally instead, the share is {r['automation_share']['ai_by_file']}%.",
        f"- **A few tools do most of the work.** {ai['tactics_for_80_percent']} tactics make up 80% of "
        f"tactic uses here; in Mathlib as a whole, {ml['tactics_for_80_percent']}.",
        "- **Leaned on far more than in Mathlib** (used in at least 1% of theorems, and at least twice "
        "Mathlib's share): "
        + (
            ", ".join(f"`{t}` {s}% vs {ms}%" for t, s, ms in r["leaned_on"][:12])
            if r["leaned_on"]
            else "none"
        )
        + ".",
        f"- **Newer automation, rarely used.** `grind` and `lia` are in {ai['tactics'].get('grind', 0.0)}% "
        f"and {ai['tactics'].get('lia', 0.0)}% of these theorems, against "
        f"{ml['tactics'].get('grind', 0.0)}% and {ml['tactics'].get('lia', 0.0)}% in Mathlib, where "
        f"`omega` is down to {ml['tactics'].get('omega', 0.0)}%.",
        "",
        "## Tactics",
        "",
        "Share of theorems that use each tactic, here and in Mathlib.",
        "",
        "| tactic | tag | AI proofs | Mathlib |",
        "|---|---|---|---|",
        *[
            _row([f"`{t}`", atlas.TACTIC_TAGS[t], f"{s}%", f"{ml['tactics'].get(t, 0.0)}%"])
            for t, s in list(ai["tactics"].items())[:25]
        ],
        "",
        "## Tags and methods",
        "",
        "| tag | share of tactic uses, AI proofs | Mathlib |",
        "|---|---|---|",
        *[_row([t, f"{s}%", f"{ml['tags'][t]}%"]) for t, s in ai["tags"].items()],
        "",
        "| method | share of theorems, AI proofs | Mathlib |",
        "|---|---|---|",
        *[
            _row([meth, f"{s}%", f"{ml['methods'].get(meth, 0.0)}%"])
            for meth, s in sorted(ai["methods"].items(), key=lambda kv: -kv[1])
        ],
        "",
        "## By source",
        "",
        "| source | files | problems | steps | theorems | median lines | top tactics |",
        "|---|---|---|---|---|---|---|",
        *[
            _row(
                [
                    s["source"],
                    f"{s['files']:,}",
                    f"{s['problems']:,}",
                    f"{s['steps']:,}",
                    f"{s['theorems']:,}",
                    f"{s['median_lines']:g}",
                    ", ".join(f"`{t}` {v}%" for t, v in s["top_tactics"]),
                ]
            )
            for s in r["sources"]
            if s["files"] >= 20
        ],
        "",
    ]
    if r.get("by_subject"):
        out += [
            "## By subject",
            "",
            "The proofs of formal-conjectures statements, by the statements' AMS subjects (MSC2020); a file "
            f"counts under each subject of its statement. Subjects with {MIN_SUBJECT:,} theorems or more. "
            "Automation: the computational and analytic share of tactic uses.",
            "",
            _row(["subject", "problems", "files", "theorems", "automation", "top tactics"]),
            _row(["---", "---:", "---:", "---:", "---:", "---"]),
            *(
                _row(
                    [
                        s["subject"],
                        f"{s['problems']:,}",
                        f"{s['files']:,}",
                        f"{s['theorems']:,}",
                        f"{s['automation']}%",
                        ", ".join(f"`{t}` {v}%" for t, v in s["top_tactics"]),
                    ]
                )
                for s in r["by_subject"]
            ),
            "",
        ]
    return "\n".join(out)


def write(folder: Path, mathlib: Path, source: str, subjects: dict[str, list[int]] | None = None) -> dict:
    proofs = read_all(folder)
    r = build(proofs, mathlib_profile(mathlib), subjects)
    out = paths.root() / "atlas"
    paths.write_atomic(out / "agents.md", markdown(r, source))
    paths.write_atomic(out / "agents.json", json.dumps(r, ensure_ascii=False, indent=1) + "\n")
    return r
