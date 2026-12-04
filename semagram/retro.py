"""Big Lean proofs read backwards, from the main theorem down (M21, `python -m semagram retro`).

Nine Lean projects state one main theorem each. Its lemma tree is every declaration of the
project that the theorem's proof reaches through the names it cites, each at its shortest
distance from the theorem. Each step is read as the atlas reads Mathlib: its tactics and their
tags, the methods that show in it, and the Mathlib field it cites most. Two questions, each with
a hypothesis written before the count:

- H14: is a big proof layered, with automation rising from the glue at the top to the computation
  at the bottom?
- H15: would the atlas have suggested the moves: do the tactics that make up 80% of a field's
  uses in Mathlib make up most of the uses in the steps that cite that field?

The projects are read as text from the clones `projects` reads, never built.
"""

from __future__ import annotations

import json
import math
import re
from collections import Counter, defaultdict, deque
from dataclasses import dataclass, field
from pathlib import Path

from . import atlas, paths, projects

# Each project's main theorem, as it names it.
MAIN = {
    "FLT": "PNat.pow_add_pow_ne_pow",
    "pfr": "PFR_conjecture",
    "carleson": "classical_carleson",
    "PrimeNumberTheoremAnd": "StrongPNT",
    "sphere-eversion": "sphere_eversion",
    "flt-regular": "flt_regular",
    "brownian-motion": "isBrownianReal_brownian",
    "Sphere-Packing-Lean": "SpherePacking.MainTheorem",
    "seymour": "Matroid.RankFinite.isRegular_iff_isGood",
}
MIN_TREE = 30  # a tree needs this many theorems to count for H14 and H15
GAP = 5.0  # H14: points of automation the deepest third must have over the top third
COVER = 75.0  # H15: the share of tactic uses the fields' 80% sets must cover in every tree
THEOREM_KINDS = ("theorem", "lemma")
# A name after a dot: the field in `h.trans`, `(f x).symm`, `(·.isRegular)`, `lemma.mk`.
TAIL_RE = re.compile(r"\.([^\W\d][\w'!?]*)")


@dataclass
class Step:
    """One declaration of a project, as the tree sees it."""

    name: str
    kind: str
    file: str
    tactics: list[str]
    open: bool  # its proof still has `sorry`
    uses: set[str] = field(default_factory=set)  # the project's declarations it cites
    cites: list[str] = field(default_factory=list)  # the Mathlib fields of what it cites, once each
    methods: list[str] = field(default_factory=list)


def tactic_sets(mathlib: Path) -> tuple[dict[str, str], dict[str, set[str]]]:
    """Where each Mathlib theorem lives, and each field's 80% set: its most used tactics, counted
    as the atlas counts them (proofs that use each), until they make up 80% of the field's uses."""
    home: dict[str, str] = {}
    uses: dict[str, Counter] = defaultdict(Counter)
    for f, files in atlas.fields_of(mathlib).items():
        for p in files:
            for t in projects.read_theorems(p.read_text(encoding="utf-8", errors="replace")):
                home.setdefault(t["name"], f)
                uses[f].update(t["tactics"])
    sets = {}
    for f, c in uses.items():
        total, cover, chosen = sum(c.values()), 0, set()
        for t, n in c.most_common():
            if cover >= 0.8 * total:
                break
            cover += n
            chosen.add(t)
        sets[f] = chosen
    return home, sets


def read_steps(folder: Path, home: dict[str, str]) -> dict[str, Step]:
    """Every declaration people wrote in a project, with what it cites."""
    decls = []
    for p in projects.lean_files(folder):
        rel = p.relative_to(folder).as_posix()
        if projects.GENERATED.search(rel):
            continue
        for d in atlas.declarations(p.read_text(encoding="utf-8", errors="replace")):
            body = atlas.ASSIGN_RE.sub(" ", d.body)
            decls.append((d, set(atlas.TOKEN_RE.findall(body)), set(TAIL_RE.findall(body)), rel))
    names = {d.name for d, _, _, _ in decls}
    # Dot notation names a declaration by its last part only; it counts when that part is unique.
    last: dict[str, list[str]] = defaultdict(list)
    for n in names:
        last[n.rsplit(".", 1)[-1]].append(n)
    signs = atlas._signs_by_token()
    steps: dict[str, Step] = {}
    for d, words, tails, rel in decls:
        if d.name in steps:
            continue  # the same name twice (a `private` copy, another branch): the first is kept
        uses, cited = set(), set()
        for w in words:
            own = projects.resolve(w, d.opens, names)
            if own is None and "." in w:  # `lemma.field`: the lemma is cited too
                parts = w.split(".")
                prefixes = (".".join(parts[:k]) for k in range(len(parts) - 1, 0, -1))
                own = next((x for x in (projects.resolve(q, d.opens, names) for q in prefixes) if x), None)
            if own and own != d.name:
                uses.add(own)
            elif own is None and (ml := projects.resolve(w, d.opens, home)):
                cited.add(ml)
        uses |= {last[t][0] for t in tails if len(last.get(t, ())) == 1 and last[t][0] != d.name}
        steps[d.name] = Step(
            name=d.name,
            kind=d.kind,
            file=rel,
            tactics=sorted(t for t in words if t in atlas.TACTIC_TAGS),
            open="sorry" in words,
            uses=uses,
            cites=sorted(home[c] for c in cited),
            methods=sorted({m for w in words for m in signs.get(w, ())}),
        )
    return steps


def find(steps: dict[str, Step], name: str) -> str | None:
    """The full name of the main theorem: exactly `name`, or the one name ending in `.name`."""
    if name in steps:
        return name
    ends = [s for s in steps if s.endswith("." + name)]
    return ends[0] if len(ends) == 1 else None


def depths(steps: dict[str, Step], root: str) -> dict[str, int]:
    """Each declaration the root reaches, at its shortest distance from the root."""
    out = {root: 0}
    queue = deque([root])
    while queue:
        x = queue.popleft()
        for y in sorted(steps[x].uses):
            if y in steps and y not in out:
                out[y] = out[x] + 1
                queue.append(y)
    return out


def thirds(steps: list[Step], depth: dict[str, int]) -> tuple[list[Step], list[Step], list[Step]]:
    """The theorems from the top of the tree to the bottom, cut into three groups of equal size."""
    order = sorted(steps, key=lambda s: (depth[s.name], s.name))
    a, b = math.ceil(len(order) / 3), math.ceil(2 * len(order) / 3)
    return order[:a], order[a:b], order[b:]


def _automation(group: list[Step]) -> float | None:
    return projects.automation([s.tactics for s in group])


def _top(counter: Counter, n: int, total: int) -> list[list]:
    return [[k, atlas._share(v, total)] for k, v in counter.most_common(n)] if total else []


def band(group: list[Step]) -> dict:
    """What a third of the tree does: automation, its tactics and methods, the fields it cites."""
    tactics = Counter(t for s in group for t in s.tactics)
    methods = Counter(m for s in group for m in s.methods)
    cites = Counter(f for s in group for f in s.cites)
    return {
        "theorems": len(group),
        "automation": _automation(group),
        "top_tactics": _top(tactics, 5, len(group)),
        "methods": atlas._share(sum(bool(s.methods) for s in group), len(group)),
        "top_methods": _top(methods, 3, len(group)),
        "mathlib_fields": _top(cites, 3, sum(cites.values())),
    }


def coverage(group: list[Step], sets: dict[str, set[str]], fallback: str | None) -> dict:
    """How much of the tree's tactic use the atlas's 80% sets cover, each step judged by its own
    most cited field, and what falls outside them."""
    uses = inside = 0
    outside: Counter = Counter()
    for s in group:
        f = Counter(s.cites).most_common(1)[0][0] if s.cites else fallback
        chosen = sets.get(f or "", set())
        for t in s.tactics:
            uses += 1
            if t in chosen:
                inside += 1
            else:
                outside[t] += 1
    return {
        "uses": uses,
        "covered": atlas._share(inside, uses),
        "outside": [[t, atlas._share(n, uses)] for t, n in outside.most_common(6)],
    }


def read_tree(name: str, folder: Path, home: dict[str, str], sets: dict[str, set[str]]) -> dict | None:
    steps = read_steps(folder, home)
    root = find(steps, MAIN[name])
    if root is None:
        return None
    depth = depths(steps, root)
    nodes = [steps[n] for n in depth]
    theorems = [s for s in nodes if s.kind in THEOREM_KINDS]
    top, middle, bottom = thirds(theorems, depth)
    cites = Counter(f for s in theorems for f in s.cites)
    main_field = cites.most_common(1)[0][0] if cites else None
    levels = Counter(depth.values())
    # The root's own lemmas, each with how much of the tree hangs from it.
    children = sorted(
        ((c, len(depths(steps, c))) for c in steps[root].uses if c in steps),
        key=lambda cs: (-cs[1], cs[0]),
    )
    deepest = max(depth, key=lambda n: (depth[n], n))
    chain = [deepest]
    while chain[-1] != root:  # walk back up: some parent one level nearer the root
        here = chain[-1]
        chain.append(min(n for n in depth if depth[n] == depth[here] - 1 and here in steps[n].uses))
    leaves = [s for s in theorems if not (s.uses & depth.keys())]
    widest = max(range(len(levels)), key=lambda d: (levels[d], -d))
    a_top, a_bottom = _automation(top), _automation(bottom)
    commit, date = projects.describe(folder)
    repo, title = projects.PROJECTS[name]
    return {
        "project": name,
        "repo": repo,
        "title": title,
        "commit": commit,
        "date": date,
        "theorem": root,
        "file": steps[root].file,
        "declarations": len(nodes),
        "theorems": len(theorems),
        "open": sum(s.open for s in theorems),
        "depth": max(depth.values()),
        "levels": [levels[d] for d in range(max(depth.values()) + 1)],
        "leaves": atlas._share(len(leaves), len(theorems)),
        "children": [[c, n] for c, n in children[:8]],
        "fan_out": len(children),
        # The share of the rest of the tree that hangs from the root's biggest lemma.
        "carried": atlas._share(children[0][1], len(nodes) - 1) if children and len(nodes) > 1 else None,
        "widest": widest,
        "chain": chain[::-1],
        "field": main_field,
        "automation": _automation(theorems),
        "bands": {"top": band(top), "middle": band(middle), "bottom": band(bottom)},
        "rise": round(a_bottom - a_top, 1) if a_top is not None and a_bottom is not None else None,
        "coverage": coverage(theorems, sets, main_field),
        "methods": atlas._share(sum(bool(s.methods) for s in theorems), len(theorems)),
        "with_method": sum(bool(s.methods) for s in theorems),
        "method_steps": dict(Counter(m for s in theorems for m in s.methods).most_common()),
    }


def build(base: Path, mathlib: Path) -> dict:
    home, sets = tactic_sets(mathlib)
    trees = []
    for name in MAIN:
        folder = base / name
        if folder.is_dir() and (t := read_tree(name, folder, home, sets)) is not None:
            trees.append(t)
    counted = [t for t in trees if t["theorems"] >= MIN_TREE]
    rising = [t["project"] for t in counted if t["rise"] is not None and t["rise"] >= GAP]
    short = [t["project"] for t in counted if t["coverage"]["covered"] < COVER]
    outside: Counter = Counter()
    for t in counted:
        for tactic, _ in t["coverage"]["outside"]:
            outside[tactic] += 1
    steps = sum(t["theorems"] for t in counted)
    methods: Counter = Counter()
    for t in counted:
        methods.update(t["method_steps"])
    return {
        "trees": trees,
        "h14": {
            "trees": len(counted),
            "rising": rising,
            "verdict": "supported" if 3 * len(rising) >= 2 * len(counted) else "refuted",
        },
        "h15": {
            "trees": len(counted),
            "below": short,
            "verdict": "supported" if counted and not short else "refuted",
        },
        # Tactics outside the 80% sets in the most trees: the moves the atlas would not have offered.
        "outside": [[t, n] for t, n in outside.most_common(8)],
        "patterns": {
            "carried": sorted(t["carried"] for t in counted if t["carried"] is not None),
            "widest": [[t["project"], t["widest"], t["depth"]] for t in counted],
            "methods": atlas._share(sum(t["with_method"] for t in counted), steps),
            "top_methods": [[m, atlas._share(n, steps)] for m, n in methods.most_common(4)],
        },
        "sets": {f: sorted(s) for f, s in sorted(sets.items())},
        "license": projects.LICENSE,
    }


# ---------------------------------------------------------------- pages


def _pct(x: float | None) -> str:
    return "–" if x is None else f"{x}%"


def _row(cells: list) -> str:
    return "| " + " | ".join(str(c) for c in cells) + " |"


def _pairs(pairs: list[list], code: bool = True) -> str:
    return ", ".join(f"`{k}` {v}%" if code else f"{k} {v}%" for k, v in pairs) or "–"


def _span(xs: list[float]) -> str:
    return f"{xs[0]}% to {xs[-1]}%" if xs else "–"


def _link(text: str, url: str) -> str:
    return f"[{text}]({url})" if url else text


def _url(t: dict, path: str) -> str:
    return f"https://github.com/{t['repo']}/blob/{t['commit']}/{path}" if t["commit"] else ""


def tree_markdown(t: dict) -> str:
    b = t["bands"]
    cov = t["coverage"]
    theorem = _link(f"`{t['theorem']}`", _url(t, t["file"]))
    carried = (
        f" (the first carries {t['carried']}% of the rest of the tree)" if t["carried"] is not None else ""
    )
    out = [
        f"# {t['title']}, read backwards",
        "",
        "*Generated by `python -m semagram retro` from a shallow clone of "
        f"[{t['repo']}](https://github.com/{t['repo']}) at {t['commit']} ({t['date']}, {t['license']}), read "
        "as text and never built; do not edit by hand. Only counts and the names of declarations, "
        "tactics and fields are shown.*",
        "",
        f"The main theorem is {theorem}. Its proof reaches "
        f"{t['declarations']:,} of the project's declarations, {t['theorems']:,} of them theorems "
        f"({t['open']:,} still `sorry`), up to {t['depth']} steps down. It cites "
        f"{t['fan_out']} of them directly; {t['leaves']}% of the theorems cite none and rest on Mathlib "
        f"alone. The tree cites Mathlib's {t['field'] or 'no'} field most.",
        "",
        "## The tree, level by level",
        "",
        _row(["depth", *range(len(t["levels"]))]),
        _row(["---"] * (len(t["levels"]) + 1)),
        _row(["declarations", *t["levels"]]),
        "",
        f"The widest level is {t['widest']} steps down. What the main theorem cites, with how many "
        f"declarations hang from each{carried}:",
        "",
        *(f"- `{c}`: {n:,}" for c, n in t["children"]),
        "",
        "The longest path down, from the theorem to the deepest step:",
        "",
        " → ".join(f"`{n}`" for n in t["chain"]),
        "",
        "## From the top of the tree to the bottom",
        "",
        "The tree's theorems, in order of depth, cut into three groups of equal size.",
        "",
        _row(["third", "theorems", "automation", "most used tactics", "a named method", "fields cited"]),
        _row(["---", "---:", "---:", "---", "---:", "---"]),
        *(
            _row(
                [
                    label,
                    b[k]["theorems"],
                    _pct(b[k]["automation"]),
                    _pairs(b[k]["top_tactics"]),
                    _pct(b[k]["methods"]),
                    _pairs(b[k]["mathlib_fields"], code=False),
                ]
            )
            for k, label in (("top", "top"), ("middle", "middle"), ("bottom", "bottom"))
        ),
        "",
        f"From the top third to the bottom one, automation changes by {t['rise']:+} points (H14 asks "
        f"for a rise of {GAP:g})."
        if t["rise"] is not None
        else "No automation to compare.",
        "",
        "## Would the atlas have suggested the moves?",
        "",
        f"Each step is matched with the Mathlib field it cites most. That field's 80% set, the tactics "
        f"that make up 80% of its uses in Mathlib, covers {_pct(cov['covered'])} of the tree's "
        f"{cov['uses']:,} tactic uses (H15 asks for {COVER:g}%). Most used outside it: "
        f"{_pairs(cov['outside'])}. One of the atlas's named methods shows in {_pct(t['methods'])} of the "
        "theorems.",
        "",
    ]
    return "\n".join(out)


def markdown(r: dict) -> str:
    h14, h15, pt = r["h14"], r["h15"], r["patterns"]
    out = [
        "# Big proofs, read backwards",
        "",
        "*Generated by `python -m semagram retro` from the clones `projects` reads (all "
        f"{r['license']}), read as text and never built; do not edit by hand.*",
        "",
        "Nine Lean projects each prove one main theorem. Here each theorem's proof is read from the top "
        "down: every declaration of the project it reaches, at its shortest distance from the theorem, "
        "each read as the atlas reads Mathlib. A page per project has the tree; this one compares them.",
        "",
        _row(
            [
                "project",
                "main theorem",
                "theorems",
                "open",
                "depth",
                "automation",
                "top → bottom",
                "atlas covers",
                "page",
            ]
        ),
        _row(["---", "---", "---:", "---:", "---:", "---:", "---:", "---:", "---"]),
        *(
            _row(
                [
                    t["title"],
                    f"`{t['theorem']}`",
                    f"{t['theorems']:,}",
                    f"{t['open']:,}",
                    t["depth"],
                    _pct(t["automation"]),
                    f"{_pct(t['bands']['top']['automation'])} → {_pct(t['bands']['bottom']['automation'])}",
                    _pct(t["coverage"]["covered"]),
                    f"[{t['project']}]({t['project']}.md)",
                ]
            )
            for t in r["trees"]
        ),
        "",
        "## Patterns that recur",
        "",
        f"- **One lemma carries the tree.** The main theorem cites a few of the project's declarations, "
        f"and the biggest of them carries {_span(pt['carried'])} of the rest of the tree. The statement "
        "people care about is a thin layer over one auxiliary theorem.",
        "- **Where the tree is widest.** The widest level, in steps down, against the tree's depth: "
        + ", ".join(f"{p} {w} of {d}" for p, w, d in pt["widest"])
        + ".",
        f"- **Few steps show a named method.** One of the atlas's methods shows in {pt['methods']}% of "
        f"the steps: {_pairs(pt['top_methods'], code=False)}. Most steps rewrite, simplify and apply "
        "lemmas, a move the method names do not describe.",
        "",
        "## H14: is a big proof layered?",
        "",
        f"**{h14['verdict'].capitalize()}.** Automation in the deepest third of the tree is at least "
        f"{GAP:g} points above the top third in {len(h14['rising'])} of the {h14['trees']} trees with "
        f"{MIN_TREE} or more theorems ({', '.join(h14['rising']) or 'none'}); H14 asked for two thirds.",
        "",
        "## H15: would the atlas have suggested the moves?",
        "",
        f"**{h15['verdict'].capitalize()}.** The 80% sets of the fields the steps cite cover at least "
        f"{COVER:g}% of the tactic uses in "
        f"{h15['trees'] - len(h15['below'])} of the {h15['trees']} trees"
        + (f"; below it: {', '.join(h15['below'])}." if h15["below"] else ".")
        + " Outside the sets in the most trees, the moves the atlas would not have offered: "
        + (", ".join(f"`{t}` ({n})" for t, n in r["outside"]) or "none")
        + ".",
        "",
    ]
    return "\n".join(out)


def write(base: Path | None = None, mathlib: Path | None = None, root: Path | None = None) -> dict:
    root = root or paths.root()
    r = build(base or projects.corpus(), mathlib or root / ".semagram" / "corpus" / "mathlib4" / "Mathlib")
    folder = root / "atlas" / "retro"
    folder.mkdir(parents=True, exist_ok=True)
    for t in r["trees"]:
        paths.write_atomic(folder / f"{t['project']}.md", tree_markdown({**t, "license": r["license"]}))
    paths.write_atomic(folder / "README.md", markdown(r))
    paths.write_atomic(folder / "retro.json", json.dumps(r, ensure_ascii=False, indent=1) + "\n")
    return r
