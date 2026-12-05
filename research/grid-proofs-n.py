"""T1 to T3 of research/grid-proofs-plan.md for the problems in n: the quantity scan Q and the chain C.

Run from the repository root: `python research/grid-proofs-n.py [base|t1|t2|t3|mark]` (needs numpy).

- `base` traces each blind program of research/grid-steps/ and keeps, for each n up to 200, the
  final value of every integer local, with n and a(n): the base quantities. They are cached in
  research/grid-proofs-n.json.
- `t1` runs Q on the five problems of T1: every base quantity and every result of one operation on
  two of them, scanned by the grid, restatements of the conjecture dropped, the rest ranked.
- `t2` runs C from the quantity each proof's first step introduces (T2).
- `t3` runs C along the known steps of the proofs (T3).
- `mark` writes the marks Claude gave (in MARKS below) and the frozen pieces T6 needs.

Each step adds its results to research/grid-proofs-n.json.
"""

from __future__ import annotations

import importlib.util
import json
import re
import sys
import time
from math import gcd, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from semagram.grid import bank, nodes, scan  # noqa: E402

_spec = importlib.util.spec_from_file_location("grid_steps", ROOT / "research" / "grid-steps.py")
gs = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(gs)

PROGRAMS = ROOT / "research" / "grid-steps"
OUT = ROOT / "research" / "grid-proofs-n.json"
DEPTH = 7  # Q's bank, as the plan says
CHAIN_DEPTH = 6  # C's bank with the leaves: depth 7 took 760 s to build (grid-proofs-n.md, reading 13)
T1 = ("A084068", "A245621", "A248982", "A249264", "A249265")
ALL_N = ("A173644",) + T1
OPS = ("+", "*", "gcd", "-", "//", "%")
COMMUTATIVE = {"+", "*", "gcd"}
TOP = 5
LAGS = 3  # C reads at most this many lags and this many moduli from a quantity's lines
LEAF_LIMIT = 2**62  # a leaf's first 32 values must fit the bank's 64-bit rows
# The conjecture's own recurrence, as lag -> coefficient, where it has one (step 4 of Q).
CONJECTURE = {
    "A173644": {7: 2, 14: -1},
    "A245621": {2: 4, 4: -6, 6: 4, 8: -1},
    "A248982": {2: 2, 4: 1, 6: -2, 8: -1},
    "A249265": {2: 2, 4: 1, 6: -2, 8: -1},
}
LINE_RE = re.compile(
    r"^(?P<formula>.*?)  \[(?P<kind>describes the whole sequence|a property); holds on (?P<held>\d+) terms "
    r"from n = (?P<start>-?\d+); saves (?P<saves>\d+) bits and takes (?P<takes>\d+) to say"
)
TERM_RE = re.compile(r"(?P<sign>[-+]?)\s*(?P<coef>\d+(?:/\d+)?)?\s*t\(n-(?P<lag>\d+)\)")


def load(name: str):
    return gs.load(PROGRAMS, name)


# --- the base quantities ---------------------------------------------------------------------


def trace_base(name: str) -> tuple[dict[str, dict[int, int]], list[str]]:
    """n, a(n), and the final value of every integer local of the blind program, for each n.

    The locals of `a` keep their own names. The locals of the other functions are named
    `function.local`; those of `conjecture`'s own calls to `a` are left out, because they are
    the same columns at another n. A call slower than gs.TOO_SLOW ends that function's trace.
    """
    module = load(name)
    columns: dict[str, dict[int, int]] = {"n": {}, "a": {}}
    notes = []
    for fname in ("a", "conjecture"):
        function = getattr(module, fname)
        for n in range(module.FIRST, gs.LAST_N + 1):
            began = time.perf_counter()
            function(n)
            took = time.perf_counter() - began
            result, finals, _ = gs.traced_call(module, function, n, lines=False)
            if fname == "a":
                columns["n"][n] = n
                columns["a"][n] = result
            for key, v in finals.items():
                func, local = key.split(".", 1)
                if fname == "a" and func == "a":
                    columns.setdefault(local, {})[n] = v
                elif fname == "conjecture" and func != "a":
                    columns.setdefault(key, {})[n] = v
            if took > gs.TOO_SLOW:
                notes.append(f"{fname}: stopped after n = {n} ({took:.0f} s for one call)")
                break
    return _tidy(columns), notes


def _tidy(columns: dict[str, dict[int, int]]) -> dict[str, dict[int, int]]:
    """Each column's longest run of consecutive n; drop the short, the constant and the repeats."""
    kept: dict[str, dict[int, int]] = {}
    for name, values in columns.items():
        run = gs._run(values)
        if len(run) < gs.FEWEST or len(set(run.values())) == 1:
            continue
        if any(other == run for other in kept.values()):
            continue
        kept[name] = run
    return kept


# --- Q, the quantity scan --------------------------------------------------------------------


def apply(op: str, x: int, y: int) -> int | None:
    if op == "+":
        return x + y
    if op == "*":
        return x * y
    if op == "gcd":
        return gcd(x, y)
    if op == "-":
        return x - y
    if op == "//":
        return x // y if y > 0 else None
    return x % y if y > 0 else None  # mod, defined as the grid's own % is: for a positive modulus


def spell(op: str, p: str, q: str) -> str:
    return f"gcd({p}, {q})" if op == "gcd" else f"{p} {op} {q}"


def candidates(base: dict[str, dict[int, int]]) -> dict[str, dict]:
    """The base quantities and every result of one operation on two of them, repeats dropped."""
    out: dict[str, dict] = {}
    seen: list[dict[int, int]] = []

    def add(expr: str, piece: dict, values: dict[int, int]) -> None:
        run = gs._run(values)
        if len(run) < gs.FEWEST or len(set(run.values())) == 1 or run in seen:
            return
        seen.append(run)
        out[expr] = {"piece": piece, "values": run}

    for p, values in base.items():
        add(p, {"base": p}, values)
    names = list(base)
    for op in OPS:
        for i, p in enumerate(names):
            for q in names[i + 1 :] if op in COMMUTATIVE else names:
                if p == q:
                    continue
                common = sorted(set(base[p]) & set(base[q]))
                values = {}
                for n in common:
                    v = apply(op, base[p][n], base[q][n])
                    if v is not None:
                        values[n] = v
                add(spell(op, p, q), {"op": op, "of": [p, q]}, values)
    return out


def parse(line: str) -> dict:
    m = LINE_RE.match(line)
    if not m:
        return {"formula": line.split("  [")[0], "whole": False, "held": 0, "saves": 0, "takes": 999}
    return {
        "formula": m.group("formula"),
        "whole": m.group("kind").startswith("describes"),
        "held": int(m.group("held")),
        "start": int(m.group("start")),
        "saves": int(m.group("saves")),
        "takes": int(m.group("takes")),
    }


def lines_of(values: dict[int, int], grid, limit: int = 6) -> list[str]:
    found = scan.scan(values, grid)
    return scan.digest(found, max(values), limit=limit)


def coefficients(formula: str) -> dict[int, str]:
    """A recurrence line's terms t(n - lag), as lag -> signed coefficient; {} if it has none."""
    if not formula.startswith("t(n) =") or "t(n-" not in formula:
        return {}
    out = {}
    for m in TERM_RE.finditer(formula.split("=", 1)[1]):
        coef = (m.group("coef") or "1").replace(" ", "")
        out[int(m.group("lag"))] = ("-" if m.group("sign") == "-" else "") + coef
    return out


def restates(formula: str, own: str, conjecture: dict[int, int] | None) -> bool:
    """Step 4 of Q: the line is a(n)'s own description, or a recurrence with the homogeneous part of
    a(n)'s own recurrence or of the conjecture's."""
    if formula == own:
        return True
    mine = coefficients(formula)
    if not mine:
        return False
    if mine == coefficients(own):
        return True
    return bool(conjecture) and mine == {lag: str(c) for lag, c in conjecture.items()}


def quantity_scan(name: str, base: dict[str, dict[int, int]], grid) -> dict:
    """Q on one problem: every candidate's strongest and shortest whole-sequence line; the top five."""
    own_lines = lines_of(base["a"], grid)
    own = parse(own_lines[0])["formula"] if own_lines else ""
    rows = []
    for expr, cand in candidates(base).items():
        lines = lines_of(cand["values"], grid)
        if not lines:
            continue
        parsed = [parse(x) for x in lines]
        strongest = parsed[0]
        whole = [p for p in parsed if p["whole"]]
        shortest = min(whole, key=lambda p: (p["takes"], -p["saves"])) if whole else None
        rows.append(
            {
                "expr": expr,
                "piece": cand["piece"],
                "terms": len(cand["values"]),
                "strongest": lines[0],
                "shortest whole": next(x for x in lines if parse(x) == shortest) if shortest else None,
                "dropped": restates(strongest["formula"], own, CONJECTURE.get(name)),
                "rank key": [shortest["takes"], -shortest["saves"]]
                if shortest
                else [999, -strongest["saves"]],
            }
        )
    kept = sorted((r for r in rows if not r["dropped"]), key=lambda r: r["rank key"])
    return {
        "own line": own_lines[0] if own_lines else None,
        "candidates": len(rows),
        "dropped": sum(r["dropped"] for r in rows),
        "top": kept[:TOP],
        "all": rows,
    }


# --- C, the chain ----------------------------------------------------------------------------


def leaf_name(name: str) -> str:
    return "q_" + re.sub(r"[^A-Za-z0-9]+", "_", name).strip("_")


def fits(values: dict[int, int]) -> bool:
    return all(abs(values.get(i, 0)) < LEAF_LIMIT for i in range(bank.LENGTH))


def build_with_leaves(leaves: dict[str, dict[int, int]], depth: int):
    """A bank whose leaves also hold these columns, each at its own n (0 where it has none). The
    leaves stay registered: call `unregister` after the scans that use the bank."""
    for name, values in leaves.items():
        nodes.NODES[name] = nodes.Node(
            name, 0, lambda count, v=values: [v.get(i, 0) for i in range(count)], reason="a chain quantity"
        )
    nodes.DEFAULT = BASE_DEFAULT + tuple(leaves)
    return bank.build(depth)


def unregister(leaves: dict[str, dict[int, int]]) -> None:
    nodes.DEFAULT = BASE_DEFAULT
    for name in leaves:
        nodes.NODES.pop(name, None)


BASE_DEFAULT = nodes.DEFAULT


def moves(lines: list[str]) -> tuple[list[int], list[int]]:
    """The lags (terms t(n - p) of whole-sequence lines) and moduli (a `% m` on the right) a
    quantity's lines show, at most LAGS of each, smallest first."""
    lags: set[int] = set()
    mods: set[int] = set()
    for line in lines:
        p = parse(line)
        rhs = p["formula"].split("=", 1)[-1]
        if p["whole"]:
            lags |= {int(x) for x in re.findall(r"t\(n-(\d+)\)", rhs) if 0 < int(x) <= 40}
        mods |= {int(x) for x in re.findall(r"(?:%|mod)\s*\(?(\d+)\)?", rhs) if 2 <= int(x) <= 64}
    return sorted(lags)[:LAGS], sorted(mods)[:LAGS]


def chain(
    base: dict[str, dict[int, int]],
    given: dict[str, dict[int, int]],
    grid,
    rounds: int = 3,
    also_plain: bool = True,
) -> list[dict]:
    """C from the given quantities. Each round: read the lags and moduli of each starting quantity's
    lines; form Y(n) - Y(n - p) and Y mod m for every other known quantity Y; scan each with the
    starting quantities and the known ones as leaves; keep the strong lines that use a leaf. The
    targets those lines describe start the next round.

    With `also_plain`, each round also scans every known quantity Y itself with the same leaves:
    C+, declared in grid-proofs-n.md (reading 9) as an extra the plan does not have, and reported apart.
    """
    known = {**base, **given}
    starters = dict(given)
    out = []
    for r in range(1, rounds + 1):
        if not starters:
            break
        descriptions = {}
        targets: dict[str, dict] = {}
        for xname, xvals in starters.items():
            xlines = lines_of(xvals, grid, limit=4)
            lags, mods = moves(xlines)
            descriptions[xname] = {"lines": xlines, "lags": lags, "moduli": mods}
            for yname, yvals in known.items():
                if yname == xname:
                    continue
                for p in lags:
                    v = {n: yvals[n] - yvals[n - p] for n in yvals if n - p in yvals}
                    targets.setdefault(
                        f"{yname}(n) - {yname}(n-{p})",
                        {"move": {"lag": p, "of": yname, "from": xname}, "values": v},
                    )
                for m in mods:
                    v = {n: yvals[n] % m for n in yvals}
                    targets.setdefault(
                        f"{yname} mod {m}", {"move": {"mod": m, "of": yname, "from": xname}, "values": v}
                    )
        if also_plain:
            for yname, yvals in known.items():
                targets.setdefault(yname, {"move": {"plain": yname}, "values": yvals})
        leaves = {leaf_name(k): v for k, v in {**known, **starters}.items() if fits(v)}
        legend = {leaf_name(k): k for k in {**known, **starters} if leaf_name(k) in leaves}
        began = time.perf_counter()
        leafy = build_with_leaves(leaves, CHAIN_DEPTH)
        built = time.perf_counter() - began
        found = []
        try:
            for tname, t in targets.items():
                run = gs._run(t["values"])
                if len(run) < gs.FEWEST or len(set(run.values())) == 1:
                    continue
                res = scan.scan(run, leafy)
                lines = scan.digest(res, max(run), limit=12)
                # A line that uses only the target's own quantity, or the one it was formed from,
                # restates the definition (a telescoping sum, or t = itself): it does not count.
                own = {leaf_name(tname), leaf_name(t["move"].get("of") or t["move"].get("plain") or "")}
                others = [k for k in leaves if k not in own]
                used = [x for x in lines if any(re.search(rf"\b{k}\b", x.split("  [")[0]) for k in others)]
                if used:
                    found.append({"target": tname, "move": t["move"], "lines": used[:3], "values": run})
        finally:
            unregister(leaves)
        out.append(
            {
                "round": r,
                "starters": descriptions,
                "leaves": legend,
                "targets": len(targets),
                "bank seconds": round(built, 1),
                "found": [{k: v for k, v in f.items() if k != "values"} for f in found],
            }
        )
        # The next round starts from the chain targets (not the plain ones) that a line used a leaf for.
        nxt = [f for f in found if "plain" not in f["move"]]
        nxt.sort(key=lambda f: -parse(f["lines"][0])["saves"])
        starters = {f["target"]: f["values"] for f in nxt[:LAGS]}
        known = {**known, **starters}
    return out


# --- the given quantities (T2) and the known steps (T3) --------------------------------------


def _square_triangular(count: int) -> dict[int, tuple[int, int]]:
    """N(n) with N(N + 1) / 2 a square, and the root m, for n = 1..count. The first ten come from
    the blind program's own search; the rest from N(n + 1) = 6 N(n) - N(n - 1) + 2, which the
    search's first ten satisfy (checked below)."""
    module = load("A084068")
    first = {n: module.square_triangular(n) for n in range(1, 11)}
    for n in range(3, 11):
        assert first[n][0] == 6 * first[n - 1][0] - first[n - 2][0] + 2
    out = dict(first)
    for n in range(11, count + 1):
        big = 6 * out[n - 1][0] - out[n - 2][0] + 2
        out[n] = (big, isqrt(big * (big + 1) // 2))
    return out


def _pell_parts(count: int) -> tuple[dict[int, int], dict[int, int]]:
    """The insight's P and H: N = 2P^2, N + 1 = H^2, or the other way round."""
    p, h = {}, {}
    for n, (big, _) in _square_triangular(count).items():
        if big % 2 == 0:
            p[n], h[n] = isqrt(big // 2), isqrt(big + 1)
        else:
            p[n], h[n] = isqrt((big + 1) // 2), isqrt(big)
        assert (2 * p[n] ** 2, h[n] ** 2) in ((big, big + 1), (big + 1, big))
    return p, h


def _icbrt(v: int) -> int:
    r = round(abs(v) ** (1 / 3)) if v else 0
    while r**3 > abs(v):
        r -= 1
    while (r + 1) ** 3 <= abs(v):
        r += 1
    return r


def _fibs(limit: int) -> list[int]:
    fs = [0, 1]
    while fs[-1] < limit:
        fs.append(fs[-1] + fs[-2])
    return fs


def _is_fib(v: int, fs: set[int]) -> int:
    return int(v in fs)


def given_t2(name: str, base: dict[str, dict[int, int]]) -> dict[str, dict[int, int]]:
    """The quantity the proof's first step introduces, from the semagram's insight: line."""
    a = base["a"]
    ns = sorted(a)
    if name == "A084068":  # the Pell numbers P and H with N = 2P^2, N + 1 = H^2 or the other way round
        p, h = _pell_parts(max(ns))
        return {"P": {n: p[n] for n in ns}, "H": {n: h[n] for n in ns}}
    if name == "A245621":  # the even-place term, and whether it is a cube
        return {
            "even term": {n: a[n] if n % 2 == 0 else 0 for n in ns},
            "even term - icbrt^3": {n: a[n] - _icbrt(a[n]) ** 3 if n % 2 == 0 else 0 for n in ns},
        }
    if name == "A249265":  # the even-place term, and whether it is a Fibonacci number
        fs = set(_fibs(max(a.values()) * 4))
        return {
            "even term": {n: a[n] if n % 2 == 0 else 0 for n in ns},
            "even term is Fibonacci": {n: _is_fib(a[n], fs) if n % 2 == 0 else 0 for n in ns},
        }
    if name == "A248982":  # the average, and whether the term that would lift it is a Fibonacci number
        fs_list = _fibs(max(a.values()) * 4)
        fs = set(fs_list)
        s = base["s"]
        average = {n: s[n] // n for n in ns if n in s}
        lift = {}
        for n in ns:
            if n - 1 not in s:
                continue
            nxt = next(f for f in fs_list if f > s[n - 1] // (n - 1))
            lift[n] = n * nxt - s[n - 1]
        return {
            "average": average,
            "lifting term": lift,
            "lifting term is Fibonacci": {n: _is_fib(v, fs) for n, v in lift.items()},
        }
    if name == "A249264":  # where n(5n - 3)/2 is also triangular

        def tri_gap(v: int) -> int:
            r = isqrt(8 * v + 1)
            return 8 * v + 1 - r * r

        return {
            "heptagonal": {n: n * (5 * n - 3) // 2 for n in ns},
            "heptagonal's triangular gap": {n: tri_gap(n * (5 * n - 3) // 2) for n in ns},
        }
    raise KeyError(name)


def steps_t3(name: str, base: dict[str, dict[int, int]]) -> list[dict]:
    """The proof's steps in order, each with what it says and the quantities it names (columns)."""
    a = base["a"]
    ns = sorted(a)
    if name == "A173644":
        d = {n: base["r"][n] - n for n in base["r"]}
        return [
            {
                "says": "write the square as (n + d)^2, so 7m = d(2n + d)",
                "names": {
                    "d": d,
                    "n + d": {n: n + d[n] for n in d},
                    "2n + d": {n: 2 * n + d[n] for n in d},
                    "7a": {n: 7 * a[n] for n in ns},
                },
            },
            {"says": "the least d depends only on n mod 7", "names": {}},
            {"says": "raise n by 7: d stays, a(n) grows by 2d", "names": {}},
            {"says": "each class mod 7 is a straight line: the conjecture", "names": {}},
        ]
    if name == "A245621":
        j3 = {n: ((n - 1) // 2) ** 3 for n in ns}
        return [
            {
                "says": "even-gap: lifting the average from j^3 to (j + 1)^3 across an even step takes "
                "exactly the even term",
                "names": {
                    "s": base["s"],
                    "average": {n: base["s"][n] // n for n in base["s"]},
                    "j^3": j3,
                    "even term": {n: a[n] if n % 2 == 0 else 0 for n in ns},
                },
            },
            {"says": "cubes-apart: no cube lies strictly between j^3 and (j + 1)^3", "names": {}},
            {"says": "reduction: every step is forced unless an even term is a cube", "names": {}},
            {
                "says": "no-cube: 7j^3 + 12j^2 + 8j + 2 is never a cube (a cubic curve with no point)",
                "names": {},
            },
            {"says": "no congruence rules it out, because j = -1 is a point", "names": {}},
        ]
    if name == "A084068":
        st = _square_triangular(max(ns))
        p, h = _pell_parts(max(ns))
        big = {n: st[n][0] for n in ns}
        return [
            {
                "says": "N(N + 1) = 2m^2: one of N and N + 1 is a square, the other twice a square",
                "names": {
                    "N": big,
                    "N + 1": {n: v + 1 for n, v in big.items()},
                    "m": {n: st[n][1] for n in ns},
                },
            },
            {
                "says": "Pell numbers P and companions H, H^2 - 2P^2 = +1 or -1 in turn: N = 2P^2, "
                "N + 1 = H^2 or the other way round",
                "names": {"P": p, "H": h},
            },
            {"says": "m = PH", "names": {}},
            {"says": "gcd(N, m) is P or H", "names": {}},
            {"says": "the recurrence picks out exactly that gcd", "names": {}},
        ]
    if name == "A248982":
        g = given_t2("A248982", base)
        return [
            {
                "says": "each new term keeps the average or lifts it to the next Fibonacci number",
                "names": {"average": g["average"]},
            },
            {
                "says": "the choice is forced as long as no lifting term is a Fibonacci number",
                "names": {
                    "lifting term": g["lifting term"],
                    "lifting term is Fibonacci": g["lifting term is Fibonacci"],
                },
            },
            {
                "says": "lemma: F(n + 2) + c F(n + 1) is never a Fibonacci number for 2 <= c < F(n + 2)",
                "names": {},
            },
        ]
    if name == "A249264":
        g = given_t2("A249264", base)
        return [
            {
                "says": "the pattern breaks when n(5n - 3)/2, used at an odd place, is also triangular",
                "names": g,
            },
            {"says": "such collisions are the solutions of a Pell equation", "names": {}},
            {"says": "the first one past the start is 121771 = 221 * 1102 / 2 = 493 * 494 / 2", "names": {}},
        ]
    if name == "A249265":
        g = given_t2("A249265", base)
        return [
            {"says": "every step is forced unless a term at an even place is a Fibonacci number", "names": g},
            {"says": "the addition formula shows F(n + 1) + 2n F(n) never is", "names": {}},
        ]
    raise KeyError(name)


# --- the marks (filled in after reading the output; see grid-proofs-n.md) -------------------

NA = "not applicable: picture"
SAME_RUN = "the same run as the transition before: no new quantity"
MARKS: dict = {
    "marks": {
        "T1": {
            "A084068": "partly",
            "A245621": "not",
            "A248982": "not",
            "A249264": "not",
            "A249265": "not",
        },
        "T2": {
            "A084068": "not",
            "A245621": "not",
            "A248982": "not",
            "A249264": "not",
            "A249265": "not",
        },
        "T3": {
            "A173644": ["found", "found", "not"],
            "A245621": ["not", "not", "not", "not"],
            "A084068": ["not", "found", "not", "not"],
            "A248982": ["not", "not"],
            "A249264": ["not", "not"],
            "A249265": ["not"],
            "A269815": [NA, NA],
            "A270088": [NA, NA],
            "A270287": [NA, NA],
            "A271005": [NA],
            "A271061": [NA, NA],
        },
    },
    "frozen": [
        {
            "problem": "A084068",
            "test": "T1",
            "mark": "partly",
            "tool": "Q",
            "piece": {
                "kind": "quantity",
                "expression": "square_triangular.big",
                "base locals": ["square_triangular.big"],
                "op": None,
                "note": "big = 2r^2, r the root, in the blind program's square_triangular",
            },
            "line": "t(n) = 34 t(n-1) - t(n-2) + 4, on 7 terms",
        },
        {
            "problem": "A173644",
            "test": "T3",
            "transition": "1 -> 2",
            "mark": "found",
            "tool": "C, the scan of a starting quantity",
            "piece": {
                "kind": "quantity",
                "expression": "r - n",
                "base locals": ["r"],
                "op": "-",
                "note": "d, the step from n to the least root r",
            },
            "line": "d: t(n) = (7 - ((n + n) % 7)), on 200 terms",
        },
        {
            "problem": "A173644",
            "test": "T3",
            "transition": "2 -> 3",
            "mark": "found",
            "tool": "C",
            "piece": {
                "kind": "chain move",
                "move": "lag 7 of a",
                "lag from": "n + d: t(n) = t(n-7) + 7",
                "leaves used": ["d"],
            },
            "line": "a(n) - a(n-7): t(n) = (q_d + q_d), on 193 terms",
        },
        {
            "problem": "A084068",
            "test": "T3",
            "transition": "2 -> 3",
            "mark": "found",
            "tool": "C",
            "piece": {
                "kind": "chain move",
                "move": "lag 1 of m",
                "lag from": "N: t(n) = 6 t(n-1) - t(n-2) + 2",
                "leaves used": ["P", "H"],
                "note": "m is the root of N(N + 1)/2, named at step 1; the sum telescopes to m(n) - m(1)",
            },
            "line": "m(n) - m(n-1): t(2) + ... + t(n) = ((q_P * q_H) - 1), on 199 terms",
        },
    ],
}


# --- running ---------------------------------------------------------------------------------


def read_out() -> dict:
    return json.loads(OUT.read_text(encoding="utf-8")) if OUT.exists() else {}


def write_out(results: dict) -> None:
    OUT.write_bytes((json.dumps(results, indent=1, ensure_ascii=False) + "\n").encode("utf-8"))


def write_part(key: str, value) -> None:
    """Set one key of the output file, re-reading it first: the steps may run side by side."""
    current = read_out()
    current[key] = value
    write_out(current)


def bases(results: dict) -> dict[str, dict[str, dict[int, int]]]:
    return {
        name: {col: {int(n): v for n, v in vals.items()} for col, vals in b["columns"].items()}
        for name, b in results["base"].items()
    }


def strip(rows: list[dict]) -> list[dict]:
    return [{k: v for k, v in r.items() if k != "values"} for r in rows]


def main(step: str, only: list[str] | None = None) -> None:
    """Run one step; with `only`, run just those problems and keep the others' results."""
    results = read_out()
    if step == "base":
        results["base"] = {}
        for name in ALL_N:
            cols, notes = trace_base(name)
            results["base"][name] = {"columns": cols, "notes": notes}
            print(name, sorted(cols), notes, flush=True)
        write_out(results)
        return
    grid = bank.build(DEPTH)
    base = bases(results)
    if step == "t1":
        results["T1"] = {}
        for name in T1:
            q = quantity_scan(name, base[name], grid)
            results["T1"][name] = q
            print(f"== {name}: {q['candidates']} candidates, {q['dropped']} dropped; a(n): {q['own line']}")
            for r in q["top"]:
                print(f"   {r['expr']:<24} {(r['shortest whole'] or r['strongest'])[:150]}", flush=True)
            write_part("T1", results["T1"])
    elif step == "t2":
        results["T2"] = results.get("T2", {}) if only else {}
        for name in only or T1:
            given = given_t2(name, base[name])
            rounds = chain(base[name], given, grid)
            results["T2"][name] = {"given": sorted(given), "rounds": rounds}
            write_part("T2", results["T2"])
            print(f"== {name}: given {sorted(given)}")
            show_rounds(rounds)
    elif step == "t3":
        results["T3"] = results.get("T3", {}) if only else {}
        for name in only or ALL_N:
            steps = steps_t3(name, base[name])
            transitions = []
            named: dict[str, dict[int, int]] = {}
            done: dict[tuple, list] = {}  # a transition that names nothing new reruns nothing
            for k in range(len(steps) - 1):
                named.update(steps[k]["names"])
                key = tuple(sorted(named))
                fresh = key not in done
                if fresh:
                    done[key] = chain(base[name], dict(named), grid) if named else []
                rounds = done[key]
                transitions.append(
                    {
                        "from": steps[k]["says"],
                        "to": steps[k + 1]["says"],
                        "given": sorted(named),
                        "rounds": rounds if fresh else SAME_RUN,
                    }
                )
                print(f"== {name}: step {k + 1} -> {k + 2}: given {sorted(named)}")
                show_rounds(rounds)
                results["T3"][name] = transitions
                write_part("T3", results["T3"])
    elif step == "mark":
        write_part("marks", MARKS.get("marks", {}))
        write_part("frozen", MARKS.get("frozen", []))


def show_rounds(rounds: list[dict]) -> None:
    for r in rounds:
        print(f"   round {r['round']}: {r['targets']} targets, bank {r['bank seconds']} s")
        for xname, d in r["starters"].items():
            first = d["lines"][0][:130] if d["lines"] else "(nothing strong)"
            print(f"     [{xname}] lags {d['lags']} moduli {d['moduli']}: {first}")
        for f in r["found"]:
            print(f"     -> {f['target']}: {f['lines'][0][:150]}", flush=True)


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "t1", sys.argv[2:] or None)
