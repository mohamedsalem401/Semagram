"""Finder D of research/grid-digits-plan.md: a rule's picture as a digit automaton.

The automaton reads the binary digits of t, x and y together, lowest first, one triple per step.
When all three numbers are 0, the output of the state it has reached is the cell's own value at
stage t. Its states are pictures of the 2-kernel: after k triples with low parts a, b, c, the
state is the picture (t, x, y) -> cell(2^k t + a, 2^k x + b, 2^k y + c). The quadrant x, y >= 0 is
enough, since the rule and the seed are symmetric under x -> -x and y -> -y.

D fits on stages t < 128 and 0 <= x, y < 128 only. A new picture is a known state when the two
agree on their common window, of side 128 / 2^k at depth k. A state still new at depth 5 (side 4)
means no automaton. The automaton is then checked on every cell of stages 0 to 511 with
0 <= x, y <= 511; D never saw stages 128 to 511.

Run: python research/grid-digits.py [procs]      (writes research/grid-digits.json)
     python research/grid-digits.py --rule RULE  (prints one rule's result)
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
FIT = 128  # D sees stages and coordinates below this
CHECK = 512  # every cell of stages and coordinates below this is checked
BITS = 9  # 2^9 = CHECK
DEEPEST_NEW = 4  # a state first met deeper than this means no automaton
ABOUT = (
    "Finder D (grid-digits.py) on the plan's targets (grid-digits-plan.md): each rule's cell as a "
    "digit automaton reading (t, x, y) lowest digit first, x, y >= 0. delta[q][a + 2b + 4c] is the "
    "state after reading digits a of t, b of x and c of y; out[q] is the cell when all three are 0; "
    "the start is state 0. Fitted on t, x, y < 128; checked on every cell of t, x, y < 512. "
    "Report: grid-digits.md."
)


def quadrant(rule: int, stages: int = CHECK, side: int = CHECK) -> np.ndarray:
    """cell(t, x, y) for t < stages and 0 <= x, y < side, from one ON cell at the origin."""
    r = stages + 2
    g = np.zeros((2 * r + 1, 2 * r + 1), dtype=np.int8)
    g[r, r] = 1
    bits = np.array([(rule >> v) & 1 for v in range(10)], dtype=np.int8)
    bg = 0
    out = np.empty((stages, side, side), dtype=np.int8)
    for t in range(stages):
        out[t] = g[r : r + side, r : r + side]
        p = np.pad(g, 1, constant_values=bg)
        k = p[2:, 1:-1] + p[:-2, 1:-1] + p[1:-1, 2:] + p[1:-1, :-2]
        g = bits[g + 2 * k]
        bg = int(bits[bg + 8 * bg])
    return out


def fit(cube: np.ndarray, deepest_new: int = DEEPEST_NEW) -> dict:
    """The states reached from the picture itself, each digit triple at a time (breadth first)."""
    side = cube.shape[0]
    states: list[tuple[int, int, int, int]] = []  # (depth k, a, b, c)
    known: dict[tuple[int, bytes], list[int]] = {}  # (window side, picture cut to it) -> states
    delta: list[list[int]] = []
    ambiguous = 0

    def picture(k, a, b, c):
        s = 1 << k
        return cube[a::s, b::s, c::s][: side >> k, : side >> k, : side >> k]

    def add(state):
        states.append(state)
        p = picture(*state)
        w = p.shape[0]
        while w >= 1:  # a state is compared with a deeper picture on that picture's window
            known.setdefault((w, p[:w, :w, :w].tobytes()), []).append(len(states) - 1)
            w //= 2
        return len(states) - 1

    add((0, 0, 0, 0))
    i = 0
    while i < len(states):
        k, a, b, c = states[i]
        if k > deepest_new:
            return {"found": False, "why": f"a state is still new at depth {k}", "states": len(states)}
        row = []
        for code in range(8):
            e0, e1, e2 = code & 1, (code >> 1) & 1, (code >> 2) & 1
            child = (k + 1, a + (e0 << k), b + (e1 << k), c + (e2 << k))
            pc = picture(*child)
            hits = known.get((pc.shape[0], pc.tobytes()), [])
            ambiguous += len(hits) > 1
            row.append(hits[0] if hits else add(child))
        delta.append(row)
        i += 1
    out = [int(cube[a, b, c]) for _, a, b, c in states]
    stable = all(out[delta[q][0]] == out[q] for q in range(len(states)))
    return {
        "found": True,
        "states": len(states),
        "depth": max(s[0] for s in states),
        "ambiguous": ambiguous,
        "zero_stable": stable,
        "delta": delta,
        "out": out,
    }


def predict(delta: np.ndarray, out: np.ndarray, t: np.ndarray, side: int) -> np.ndarray:
    """The automaton's cell for stages t (an array) and 0 <= x, y < side, read for BITS digits."""
    x = np.arange(side, dtype=np.int32)
    flat = delta.astype(np.int32).ravel()
    q = np.zeros((len(t), side, side), dtype=np.int32)
    for j in range(BITS):
        code = (
            ((t >> j) & 1)[:, None, None]
            + 2 * ((x >> j) & 1)[None, :, None]
            + 4 * ((x >> j) & 1)[None, None, :]
        )
        q = np.take(flat, 8 * q + code)
    return out[q]


def find(rule: int, fit_side: int = FIT) -> tuple[int, dict]:
    """Fit on t, x, y < fit_side (the plan's 128; a larger side only in the declared refit)."""
    cells = quadrant(rule)
    deepest = fit_side.bit_length() - 1 - 3  # the deepest new state still has a window of side 8
    res = fit(cells[:fit_side, :fit_side, :fit_side], deepest)
    if not res["found"]:
        return rule, res
    delta = np.array(res["delta"], dtype=np.int16)
    out = np.array(res["out"], dtype=np.int8)
    wrong_fit = wrong_new = 0
    first = None
    for t0 in range(0, CHECK, 32):
        ts = np.arange(t0, t0 + 32, dtype=np.int32)
        bad = predict(delta, out, ts, CHECK) != cells[t0 : t0 + 32]
        if bad.any():
            if first is None:
                tb, xb, yb = (int(v[0]) for v in np.nonzero(bad))
                first = [t0 + tb, xb, yb]
            inside = np.zeros_like(bad)
            inside[ts < fit_side] = True
            inside[:, fit_side:, :] = False
            inside[:, :, fit_side:] = False
            wrong_fit += int((bad & inside).sum())
            wrong_new += int((bad & ~inside).sum())
    res["check"] = {
        "passed": first is None,
        "wrong_in_fit": wrong_fit,
        "wrong_new": wrong_new,
        "first": first,
    }
    return rule, res


def targets() -> list[int]:
    kernel = json.loads((ROOT / "research" / "grid-proofs-kernel.json").read_text(encoding="utf-8"))
    laws = json.loads((ROOT / "research" / "grid-proofs-laws.json").read_text(encoding="utf-8"))["rules"]
    return sorted(int(r) for r, v in kernel.items() if v["kind"] == "automatic" and r not in laws)


CONTROLS = {"negative": [137, 782], "positive": [43, 73, 245]}
FAMILY_RE = re.compile(r"Rule (\d+)\b")


def family(rules: list[int]) -> dict:
    """The OEIS entries about each rule's 5-celled automaton, their conjectures, and who settled them."""
    sys.path.insert(0, str(ROOT))
    from semagram import oeis
    from semagram.__main__ import _settled_elsewhere

    entries = [
        e
        for e in oeis.load(only_conjectures=False)
        if "5-celled von Neumann neighborhood" in e["name"] and FAMILY_RE.search(e["name"])
    ]
    ours = set(rules)
    mine = [e for e in entries if int(FAMILY_RE.search(e["name"]).group(1)) in ours]
    conj = [e for e in mine if oeis.conjectures(e)]
    sources = _settled_elsewhere([f"A{e['number']:06d}" for e in conj])
    rows = []
    for e in conj:
        a = f"A{e['number']:06d}"
        rows.append(
            {
                "a": a,
                "rule": int(FAMILY_RE.search(e["name"]).group(1)),
                "conjectures": len(oeis.conjectures(e)),
                "settled": {name: s["entries"][a] for name, s in sources.items() if a in s["entries"]},
            }
        )
    return {"family_entries": len(entries), "on_these_rules": len(mine), "with_conjectures": rows}


if __name__ == "__main__":
    if sys.argv[1:2] == ["--family"]:
        path = ROOT / "research" / "grid-digits.json"
        result = json.loads(path.read_text(encoding="utf-8"))
        result["family"] = family([int(r) for r in result["rules"] if int(r) in set(targets())])
        path.write_bytes((json.dumps(result, separators=(",", ":")) + "\n").encode("utf-8"))
        f = result["family"]
        print(
            f"{f['on_these_rules']} of {f['family_entries']} family entries; "
            f"{len(f['with_conjectures'])} with conjectures"
        )
        sys.exit()
    if sys.argv[1:2] == ["--refit"]:
        # Not in the plan: the rules that failed, fitted again on t, x, y < 256 and checked as before.
        from functools import partial
        from multiprocessing import Pool

        path = ROOT / "research" / "grid-digits.json"
        result = json.loads(path.read_text(encoding="utf-8"))
        failed = [int(r) for r in targets() if not result["rules"][str(r)].get("check", {}).get("passed")]
        with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 3) as pool:
            again = dict(pool.imap_unordered(partial(find, fit_side=256), failed, chunksize=1))
        result["refit_256"] = {str(r): again[r] for r in sorted(again)}
        path.write_bytes((json.dumps(result, separators=(",", ":")) + "\n").encode("utf-8"))
        print({r: again[r].get("check", {}).get("passed", False) for r in sorted(again)})
        sys.exit()
    if sys.argv[1:2] == ["--rule"]:
        rule, res = find(int(sys.argv[2]))
        print(json.dumps({k: v for k, v in res.items() if k not in ("delta",)}))
        sys.exit()
    from multiprocessing import Pool

    procs = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    tg = targets()
    assert len(tg) == 150, len(tg)
    rules = tg + CONTROLS["negative"] + CONTROLS["positive"]
    with Pool(procs) as pool:
        found = dict(pool.imap_unordered(find, rules, chunksize=1))
    passed = [r for r in tg if found[r].get("check", {}).get("passed")]
    result = {
        "about": ABOUT,
        "targets": len(tg),
        "passed": len(passed),
        "controls": {
            k: {str(r): found[r].get("check", {}).get("passed", False) for r in v}
            for k, v in CONTROLS.items()
        },
        "rules": {str(r): found[r] for r in sorted(found)},
    }
    path = ROOT / "research" / "grid-digits.json"
    path.write_bytes((json.dumps(result, separators=(",", ":")) + "\n").encode("utf-8"))
    print(f"D: {len(passed)} of {len(tg)} targets pass; controls {result['controls']}")
