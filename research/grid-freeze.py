"""F1 to F4 of research/grid-freeze-plan.md: the freeze loop on six proofs' problems, and its controls.

Run from the repository root (needs numpy, for the grid's bank):

    python research/grid-freeze.py run [f1|f2|f4|all] [problem ...]
    python research/grid-freeze.py run f5 [A-number ...]
    python research/grid-freeze.py audit [problem ...]
    python research/grid-freeze.py mark

- `run` runs the loop (semagram/grid/freeze.py) from each problem's base quantities, cached in
  research/grid-proofs-n.json: F1 with freezing, F2 with freezing off, F4 on the base quantities
  each shuffled on its own. The runs go in parallel, one process each, and land in
  research/grid-freeze.json.
- `run f5` runs it on pool U2 (grid-proofs-plan.md: the 45 conjectures the terms test true and no
  entry settles, 43 entries), from each entry's terms in the OEIS mirror (.semagram/corpus/) and
  n, for the first ten lines; it is reported with no bar.
- `audit` prints, for F3, 30 dropped items per problem drawn at random with a fixed seed.
- `mark` writes the marks Claude gave (MARKS below) against the key K1 to K16.

What is frozen at the start is each problem's definition of a(n) and its conjecture, as the plan
says, written out in INITIAL: the definitions as the blind program computes them, the conjectures
as recurrences where they have one (A084068's is the gcd itself).
"""

from __future__ import annotations

import json
import random
import subprocess
import sys
import time
from multiprocessing import Pool
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from semagram.grid import freeze  # noqa: E402
from semagram.grid.quantities import Quantity  # noqa: E402
from semagram.grid.relations import mono, poly  # noqa: E402

BASE = ROOT / "research" / "grid-proofs-n.json"
OUT = ROOT / "research" / "grid-freeze.json"
PROBLEMS = ("A173644", "A084068", "A245621", "A248982", "A249264", "A249265")
DEPTH = (
    6  # the bank, as the chain C used (grid-proofs-n.py): 3 s to build and 0.5 s a scan, against 56 s and 2 s
)
SEED = 20261205
AUDIT = 30
CONJECTURES = ROOT / "research" / "oeis-conjectures.json"
U2_LINES = 10
U2_SECONDS = 300.0

A, S = mono("a"), mono("s")


def partial_sums() -> object:
    """a is the difference of the partial sums: a(n) = s(n) - s(n - 1)."""
    return poly((1, A), (-1, S), (1, mono("s@1")))


def recurrence(lags: dict[int, int]) -> object:
    """a(n) = sum of c a(n - lag), as a relation."""
    return poly((1, A), *((-c, mono(f"a@{lag}")) for lag, c in lags.items()))


INITIAL = {
    # a(n) is the least m with n^2 + 7 m a square v = r^2; the conjecture a(n) = 2 a(n-7) - a(n-14).
    "A173644": dict(
        relations=[
            poly((1, mono("v")), (-1, mono("n^2")), (-7, A)),
            poly((1, mono("v")), (-1, mono("r", "r"))),
            recurrence({7: 2, 14: -1}),
        ],
        facts=[("v", "square")],
        families={"square"},
    ),
    # a(2k) = 2 a(2k-1) - a(2k-2), a(2k+1) = 4 a(2k) - a(2k-1); N (N + 1) = big = 2 r^2; gcd(N, r) = a.
    "A084068": dict(
        relations=[
            poly((1, A), (-3, mono("a@1")), (1, mono("(-1)^n", "a@1")), (1, mono("a@2"))),
            poly((1, mono("N", "N")), (1, mono("N")), (-1, mono("big"))),
            poly((1, mono("big")), (-2, mono("r", "r"))),
            poly((1, mono("gcd(N, r)")), (-1, A)),
        ],
        facts=[],
        families={"square"},
    ),
    # The average of the first n terms is c^3: s = n c^3; the conjecture as a recurrence.
    "A245621": dict(
        relations=[
            poly((1, S), (-1, mono("n", "c", "c", "c"))),
            partial_sums(),
            recurrence({2: 4, 4: -6, 6: 4, 8: -1}),
        ],
        facts=[],
        families={"cube"},
    ),
    # The average is the Fibonacci number f, g the next one: s = n f.
    "A248982": dict(
        relations=[
            poly((1, S), (-1, mono("n", "f"))),
            partial_sums(),
            recurrence({2: 2, 4: 1, 6: -2, 8: -1}),
        ],
        facts=[("f", "Fibonacci"), ("g", "Fibonacci")],
        families={"Fibonacci"},
    ),
    # The average is the triangular number t (t + 1) / 2; the conjecture's closed forms, as the
    # recurrence they give, so that stating them on each class (K13) is not banned by it.
    "A249264": dict(
        relations=[
            poly((2, S), (-1, mono("n", "t", "t")), (-1, mono("n", "t"))),
            partial_sums(),
            recurrence({2: 3, 4: -3, 6: 1}),
        ],
        facts=[],
        families={"triangular"},
    ),
    "A249265": dict(
        relations=[
            poly((1, S), (-1, mono("n", "f"))),
            partial_sums(),
            recurrence({2: 2, 4: 1, 6: -2, 8: -1}),
        ],
        facts=[("f", "Fibonacci"), ("g", "Fibonacci"), ("h", "Fibonacci")],
        families={"Fibonacci"},
    ),
}


def columns(name: str) -> dict[str, dict[int, int]]:
    data = json.loads(BASE.read_text(encoding="utf-8"))["base"][name]["columns"]
    return {k: {int(n): v for n, v in vals.items()} for k, vals in data.items()}


def start(name: str, shuffled: bool) -> freeze.Start:
    init = INITIAL[name]
    s = freeze.prepare(columns(name), ["a"], init["relations"], init["facts"], init["families"])
    if shuffled:  # F4: every base quantity keeps its values and loses its order, each on its own
        rng = random.Random(SEED)
        base = []
        for x in s.base:
            keys = sorted(x.values)
            values = [x.values[k] for k in keys]
            rng.shuffle(values)
            base.append(
                Quantity(x.name, dict(zip(keys, values, strict=True)), x.ingredients, extended=x.extended)
            )
        s.base = base
    return s


def pool_u2() -> list[dict]:
    """The conjectures the terms test true and that no line of their entry settles."""
    data = json.loads(CONJECTURES.read_text(encoding="utf-8"))["conjectures"]
    return [c for c in data if c["test"]["result"] == "tested" and not c["settled_in_entry"]]


def start_u2(name: str) -> freeze.Start:
    """An entry with no blind program: its terms a, and n as a quantity (named j, as the catalogue
    has an n of its own), both frozen."""
    from semagram import oeis

    text = subprocess.run(
        ["git", "-C", str(oeis.corpus()), "show", f"HEAD:seq/{name[:4]}/{name}.seq"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=True,
    ).stdout
    terms = oeis.terms(oeis.parse_entry(text))
    a = Quantity("a", terms, frozenset({"a"}))
    j = Quantity("j", {n: n for n in terms}, frozenset({"j"}))
    return freeze.Start([a, j], frozen=["a", "j"])


def one(job: tuple[str, str]) -> tuple[str, str, dict]:
    mode, name = job
    from semagram.grid import bank

    grid = bank.build(DEPTH)
    lines: list[str] = []
    if mode == "F5":
        s = start_u2(name)
        run = freeze.Run(s, grid, most=U2_LINES, seconds=U2_SECONDS, log=lines.append)
    else:
        run = freeze.Run(start(name, mode == "F4"), grid, freezing=mode != "F2", log=lines.append)
    t = time.monotonic()
    out = run.go()
    out["log"] = lines
    print(
        f"{mode} {name}: {len(out['shelf'])} shelved, {out['stopped']}, {time.monotonic() - t:.0f} s",
        flush=True,
    )
    return mode, name, out


def read() -> dict:
    return json.loads(OUT.read_text(encoding="utf-8")) if OUT.exists() else {}


def write(results: dict) -> None:
    """Through a temporary file, retried: on Windows another process reading the file can make an
    open for writing fail for a moment."""
    text = json.dumps(results, indent=1, ensure_ascii=False) + "\n"
    tmp = OUT.with_suffix(".tmp")
    for wait in (0.5, 1, 2, 4, 8, 0):
        try:
            tmp.write_text(text, encoding="utf-8")
            tmp.replace(OUT)
            return
        except OSError:
            if not wait:
                raise
            time.sleep(wait)


def run(modes: list[str], names: list[str], processes: int = 6) -> None:
    jobs = [(m, n) for m in modes for n in names]
    with Pool(min(processes, len(jobs))) as pool:
        for mode, name, out in pool.imap_unordered(one, jobs):
            results = read()
            results.setdefault(mode, {})[name] = out
            write(results)


def audit(names: list[str]) -> None:
    results = read()["F1"]
    for name in names:
        dropped = results[name]["dropped"]
        rng = random.Random(SEED)
        print(f"== {name}: {len(dropped)} dropped; {min(AUDIT, len(dropped))} read")
        for i, d in enumerate(rng.sample(dropped, min(AUDIT, len(dropped)))):
            print(f"  {i + 1:2}. [{d['kind']}] {d['text'][:160]}\n      why: {d['why'][:160]}")


# Claude's marks, given after the final run of F1, F2 and F4 (grid-freeze.md says how). Line numbers
# count from 1 in each problem's shelf, in the order shelved; "side" is the side list of questions.
KEY = {
    "K1": "A084068",
    "K2": "A084068",
    "K3": "A084068",
    "K4": "A084068",
    "K5": "A084068",
    "K6": "A173644",
    "K7": "A245621",
    "K8": "A245621",
    "K9": "A245621",
    "K10": "A248982",
    "K11": "A248982",
    "K12": "A248982",
    "K13": "A249264",
    "K14": "A249264",
    "K15": "A249265",
    "K16": "A249265",
}
MARKS: dict = {
    "key": {
        "F1": {
            "K1": [26, 36],
            "K2": [8, 9],
            "K3": [19],
            "K4": [18],
            "K5": [],
            "K6": [2, 3, 7, 8, 9, 14, 15],
            "K7": [11],
            "K8": [2],
            "K9": "side",
            "K10": [8],
            "K11": [10],
            "K12": "side",
            "K13": [3, 5],
            "K14": "side",
            "K15": [7],
            "K16": "side",
        },
        "F2": {
            "K1": [],
            "K2": [],
            "K3": [],
            "K4": [],
            "K5": [],
            "K6": [17, 18, 22, 23, 24, 29, 30],
            "K7": [],
            "K8": [2],
            "K9": "side",
            "K10": [10],
            "K11": [22],
            "K12": "side",
            "K13": [4, 10],
            "K14": "side",
            "K15": [22],
            "K16": "side",
        },
    },
    # F3: each F1 shelf line as a key step, a new fact, a rebuild of an earlier line (a miss; the
    # class rebuilds are a closed form or line for one class of a quantity whose line for all n was
    # already shelved or frozen), or junk (a floor, mod or gcd built on what is known, saying
    # nothing a reader of the earlier lines needs). Lines not listed are junk.
    "F3": {
        "wrong drops": 0,
        "read": {name: 30 for name in PROBLEMS},
        "A173644": {
            "key": [2, 3, 7, 8, 9, 14, 15],
            "new": [1],
            "rebuild": [25],
            "class rebuild": [4, 5, 6, 10, 11, 12, 13, 20, 21, 22, 23, 30, 31, 32, 33, 34, 35, 40],
        },
        "A084068": {
            "key": [8, 9, 18, 19, 26, 36],
            "new": [1, 2, 3, 6, 7, 20, 31],
            "rebuild": [4, 5, 10, 11, 12, 15, 16, 17, 22, 23, 24, 25, 27, 28, 29, 30, 33, 34, 35, 37, 38],
            "class rebuild": [13, 21, 32],
        },
        "A245621": {
            "key": [2, 11],
            "new": [6, 7],
            "rebuild": [3, 4, 5, 10, 13, 14, 16, 17, 19, 20, 23, 24, 25, 26, 28, 29, 30, 33, 36, 38, 39, 40],
            "class rebuild": [12, 15],
        },
        "A248982": {
            "key": [8, 10],
            "new": [1, 2, 5, 16],
            "rebuild": [4],
            "class rebuild": [6, 7, 9, 12],
        },
        "A249264": {
            "key": [3, 5],
            "new": [1],
            "rebuild": [2, 4, 6, 11, 12, 36],
            "class rebuild": [15, 22, 24, 25, 26, 31, 34, 35, 37, 38],
        },
        "A249265": {
            "key": [7],
            "new": [1, 2, 6, 12],
            "rebuild": [3, 10],
            "class rebuild": [8, 9, 11],
        },
    },
}


def mark() -> None:
    """Write the marks with their tally: key steps on the shelf and on the side list (F1, F2),
    each F1 line's kind (F3), and the lines shelved on shuffled data (F4)."""
    results = read()
    tally: dict = {}
    for mode in ("F1", "F2"):
        got = MARKS["key"][mode]
        tally[mode] = {
            "on the shelf": [k for k in KEY if got[k] and got[k] != "side"],
            "on the side list": [k for k in KEY if got[k] == "side"],
        }
    f3 = {}
    for name in PROBLEMS:
        kinds = MARKS["F3"][name]
        lines = [n for v in kinds.values() for n in v]
        total = len(results["F1"][name]["shelf"])
        if len(lines) != len(set(lines)) or not set(lines) <= set(range(1, total + 1)):
            raise ValueError(f"{name}: a line is marked twice or is not on the shelf")
        key = {n for k, v in MARKS["key"]["F1"].items() if KEY[k] == name and v != "side" for n in v}
        if key != set(kinds["key"]):
            raise ValueError(f"{name}: the key lines of F1 and F3 differ")
        f3[name] = {k: len(v) for k, v in kinds.items()} | {"junk": total - len(lines)}
    tally["F3"] = f3
    tally["F4"] = {name: len(results["F4"][name]["shelf"]) for name in PROBLEMS}
    results["marks"] = MARKS | {"tally": tally}
    write(results)
    print(json.dumps(tally, indent=1))


if __name__ == "__main__":
    step = sys.argv[1] if len(sys.argv) > 1 else "run"
    if step == "run":
        which = sys.argv[2] if len(sys.argv) > 2 else "all"
        if which == "f5":
            run(["F5"], sys.argv[3:] or sorted({c["a"] for c in pool_u2()}))
        else:
            modes = ["F1", "F2", "F4"] if which == "all" else [which.upper()]
            run(modes, sys.argv[3:] or list(PROBLEMS))
    elif step == "audit":
        audit(sys.argv[2:] or list(PROBLEMS))
    elif step == "mark":
        mark()
