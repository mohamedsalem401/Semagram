"""Tool L of research/grid-proofs-plan.md: the picture law of a 5-cell automaton, found with no step given.

Each cell (x, y) at stage t gets a few small-valued features: residues, whether it is on an axis
or a diagonal, and its distance inside the growing edge. A law is a table over at most four
features that says, for every cell of every stage from t0 to 40, whether the cell differs from
the background. It is kept only if the same table predicts every cell of stages 41 to 80. The law
with the smallest table wins. Run: python research/grid-proofs-ca.py [rules...]
"""

from __future__ import annotations

import itertools
import json
import math
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
FIT = 40  # the last stage a law is fitted on
TEST = 80  # the last held-out stage
LATEST_START = 20  # a law must hold from some stage t0 <= this
MOST = 4  # features in a law


def background(rule: int, t: int) -> int:
    """The plane far out: all OFF at first, then each step bit (b + 8b) of the rule."""
    b = 0
    for _ in range(t):
        b = (rule >> (b + 8 * b)) & 1
    return b


def run(rule: int, last: int) -> list[np.ndarray]:
    """Stages 0..last, each an array indexed [x + R, y + R] with R = last + 3; outside is the background."""
    radius = last + 3
    g = np.zeros((2 * radius + 1, 2 * radius + 1), dtype=np.int8)
    g[radius, radius] = 1
    bits = np.array([(rule >> v) & 1 for v in range(10)], dtype=np.int8)
    out, bg = [g.copy()], 0
    for _ in range(last):
        p = np.pad(g, 1, constant_values=bg)
        k = p[2:, 1:-1] + p[:-2, 1:-1] + p[1:-1, 2:] + p[1:-1, :-2]
        g = bits[g + 2 * k]
        bg = int(bits[bg + 8 * bg])
        out.append(g.copy())
    return out


def _cap(v: np.ndarray) -> np.ndarray:
    return np.clip(v, -1, 3) + 1  # 0..4


FEATURES = {
    "on an axis": lambda t, x, y: ((x == 0) | (y == 0)).astype(np.int8),
    "on a diagonal": lambda t, x, y: (np.abs(x) == np.abs(y)).astype(np.int8),
    "x mod 2": lambda t, x, y: x % 2,
    "y mod 2": lambda t, x, y: y % 2,
    "x + y mod 2": lambda t, x, y: (x + y) % 2,
    "x mod 4": lambda t, x, y: x % 4,
    "y mod 4": lambda t, x, y: y % 4,
    "x + y mod 4": lambda t, x, y: (x + y) % 4,
    "x - y mod 4": lambda t, x, y: (x - y) % 4,
    "|x| mod 4": lambda t, x, y: np.abs(x) % 4,
    "|y| mod 4": lambda t, x, y: np.abs(y) % 4,
    "|x| + |y| mod 4": lambda t, x, y: (np.abs(x) + np.abs(y)) % 4,
    "|x| - |y| mod 4": lambda t, x, y: (np.abs(x) - np.abs(y)) % 4,
    "t mod 2": lambda t, x, y: np.full_like(x, t % 2),
    "t mod 4": lambda t, x, y: np.full_like(x, t % 4),
    "t - |x| - |y|": lambda t, x, y: _cap(t - np.abs(x) - np.abs(y)),
    "t - max(|x|, |y|)": lambda t, x, y: _cap(t - np.maximum(np.abs(x), np.abs(y))),
    "t - 2|x| - 2|y|": lambda t, x, y: _cap(t - 2 * np.abs(x) - 2 * np.abs(y)),
    "t - 2 max(|x|, |y|)": lambda t, x, y: _cap(t - 2 * np.maximum(np.abs(x), np.abs(y))),
}
NAMES = list(FEATURES)
BASE = 5  # every feature takes values 0..4


def window(t: int, strip: int | None) -> tuple[np.ndarray, np.ndarray]:
    """The cells |x|, |y| <= t + 1 (or |y| <= strip for an axis law)."""
    w = t + 1
    ys = np.arange(-w, w + 1) if strip is None else np.arange(-min(strip, w), min(strip, w) + 1)
    x, y = np.meshgrid(np.arange(-w, w + 1), ys, indexing="ij")
    return x.ravel(), y.ravel()


class Cells:
    """Every cell of stages 0..TEST in its window: the features, the stage, and (per rule) the value."""

    def __init__(self, strip: int | None = None):
        cols = {n: [] for n in NAMES}
        stage, xs, ys = [], [], []
        for t in range(TEST + 1):
            x, y = window(t, strip)
            xs.append(x)
            ys.append(y)
            stage.append(np.full(x.shape, t, dtype=np.int16))
            for n, f in FEATURES.items():
                cols[n].append(f(t, x, y).astype(np.int64))
        self.x, self.y = np.concatenate(xs), np.concatenate(ys)
        self.stage = np.concatenate(stage)
        self.f = {n: np.concatenate(v) for n, v in cols.items()}
        self.fit = self.stage <= FIT

    def values(self, rule: int) -> np.ndarray:
        stages = run(rule, TEST)
        radius = TEST + 3
        out = np.empty(self.x.shape, dtype=np.int8)
        for t in range(TEST + 1):
            m = self.stage == t
            out[m] = stages[t][self.x[m] + radius, self.y[m] + radius] ^ background(rule, t)
        return out


def _rows(cells: Cells, diff: np.ndarray, part: np.ndarray):
    """The distinct (stage, all features, value) rows of a part of the cells. A law over some of the
    features sees no more than all of them, so two rows that differ only in value rule out every law
    for the stages they share; the caller sees that as a clash at that stage."""
    full = np.zeros(int(part.sum()), dtype=np.int64)
    for n in NAMES:
        full = full * BASE + cells.f[n][part]
    st = cells.stage[part].astype(np.int64)
    d = diff[part].astype(np.int64)
    _, idx = np.unique(np.stack([st, full, d]), axis=1, return_index=True)
    return {n: cells.f[n][part][idx] for n in NAMES}, st[idx], d[idx]


def find_law(cells: Cells, diff: np.ndarray, most: int = MOST) -> dict | None:
    """The smallest table, over at most `most` features, that fits stages t0..FIT and predicts the rest."""
    f_fit, stage_fit, d_fit = _rows(cells, diff, cells.fit)
    f_test, _, d_test = _rows(cells, diff, ~cells.fit)
    stages = FIT + 1
    best = None
    for k in range(0, most + 1):
        for combo in itertools.combinations(NAMES, k):
            key = np.zeros(len(d_fit), dtype=np.int64)
            for n in combo:
                key = key * BASE + f_fit[n]
            size = BASE**k
            # how many fitted rows show 0 and 1 for each (key, stage), then the last stage of each
            seen = [
                np.bincount((key * stages + stage_fit)[d_fit == v], minlength=size * stages).reshape(
                    size, stages
                )
                > 0
                for v in (0, 1)
            ]
            last = [np.where(s.any(axis=1), stages - 1 - np.argmax(s[:, ::-1], axis=1), -1) for s in seen]
            clash = np.minimum(last[0], last[1])
            t0 = int(clash.max()) + 1 if (clash >= 0).any() else 0
            if t0 > LATEST_START:
                continue
            table = np.full(size, -1, dtype=np.int8)
            later = stage_fit >= t0
            table[key[later]] = d_fit[later]
            # held out: every cell of stages FIT+1..TEST
            hk = np.zeros(len(d_test), dtype=np.int64)
            for n in combo:
                hk = hk * BASE + f_test[n]
            if not np.array_equal(table[hk], d_test):
                continue
            used = int((table >= 0).sum())
            bits = used + math.log2(math.comb(len(NAMES), k)) + math.log2(LATEST_START + 1)
            if best is None or bits < best["bits"]:
                best = {
                    "features": list(combo),
                    "t0": t0,
                    "table": {
                        ",".join(str(int(v)) for v in np.unravel_index(i, (BASE,) * k)) if k else "": int(
                            table[i]
                        )
                        for i in np.flatnonzero(table >= 0)
                    },
                    "bits": round(bits, 1),
                }
        if best is not None:
            return best  # a law with fewer features always beats one with more of the same quality
    return None


def describe(law: dict | None) -> str:
    if law is None:
        return "no law over at most four features"
    on = [k for k, v in law["table"].items() if v == 1]
    return (
        f"from stage {law['t0']}: differs from the background exactly when ({', '.join(law['features'])})"
        f" is one of {len(on)} of {len(law['table'])} seen values; {law['bits']} bits"
    )


def main(rules: list[int]) -> None:
    cells = Cells()
    out = {}
    for r in rules:
        law = find_law(cells, cells.values(r))
        out[str(r)] = law
        print(f"Rule {r}: {describe(law)}", flush=True)
        if law:
            print("   on:", sorted(k for k, v in law["table"].items() if v == 1)[:24], flush=True)
    path = ROOT / "research" / "grid-proofs-ca.json"
    old = json.loads(path.read_text(encoding="utf-8")) if path.exists() else {}
    old.update(out)
    path.write_bytes((json.dumps(old, indent=1) + "\n").encode("utf-8"))


if __name__ == "__main__":
    main([int(a) for a in sys.argv[1:]] or [35, 73, 145, 245, 261])


def _work_init(strip):
    global _CELLS
    _CELLS = Cells(strip)


def _work(rule: int):
    return rule, find_law(_CELLS, _CELLS.values(rule))


def reach(rules: list[int], strip: int | None = None, procs: int = 10) -> dict[int, dict | None]:
    """T5: the law of every rule, run in parallel."""
    from multiprocessing import Pool

    with Pool(procs, initializer=_work_init, initargs=(strip,)) as pool:
        return dict(pool.imap_unordered(_work, rules, chunksize=4))
