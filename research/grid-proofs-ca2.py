"""L2 of research/grid-proofs-plan.md: a richer picture-law language, searched by a beam.

Same data and held-out test as tool L (grid-proofs-ca.py), with more features: residues mod 3, 6
and 8, edge distances capped at -2 and 6, and min(|x|, |y|) capped at 3. Sets of up to five
features are grown one feature at a time, keeping the 40 sets whose fitted cells clash least.
Run: python research/grid-proofs-ca2.py rules.json out.json [procs]
"""

from __future__ import annotations

import importlib.util
import json
import math
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
_spec = importlib.util.spec_from_file_location("gpca", ROOT / "research" / "grid-proofs-ca.py")
L1 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(L1)

BEAM, MOST, BASE = 40, 5, 9


def _wide(v: np.ndarray) -> np.ndarray:
    return np.clip(v, -2, 6) + 2  # 0..8


QUANT = {
    "x": lambda t, x, y: x,
    "y": lambda t, x, y: y,
    "|x|": lambda t, x, y: np.abs(x),
    "|y|": lambda t, x, y: np.abs(y),
    "|x| + |y|": lambda t, x, y: np.abs(x) + np.abs(y),
    "|x| - |y|": lambda t, x, y: np.abs(x) - np.abs(y),
    "t": lambda t, x, y: np.full_like(x, t),
}
FEATURES = dict(L1.FEATURES)
for q, f in QUANT.items():
    for m in (3, 6, 8):
        FEATURES[f"{q} mod {m}"] = lambda t, x, y, f=f, m=m: f(t, x, y) % m
FEATURES["t - |x| - |y| (wide)"] = lambda t, x, y: _wide(t - np.abs(x) - np.abs(y))
FEATURES["t - max(|x|, |y|) (wide)"] = lambda t, x, y: _wide(t - np.maximum(np.abs(x), np.abs(y)))
FEATURES["t - 2|x| - 2|y| (wide)"] = lambda t, x, y: _wide(t - 2 * np.abs(x) - 2 * np.abs(y))
FEATURES["t - 2 max(|x|, |y|) (wide)"] = lambda t, x, y: _wide(t - 2 * np.maximum(np.abs(x), np.abs(y)))
FEATURES["min(|x|, |y|)"] = lambda t, x, y: np.minimum(np.minimum(np.abs(x), np.abs(y)), 3)
NAMES = list(FEATURES)


class Cells(L1.Cells):
    def __init__(self):
        cols = {n: [] for n in NAMES}
        stage, xs, ys = [], [], []
        for t in range(L1.TEST + 1):
            x, y = L1.window(t, None)
            xs.append(x)
            ys.append(y)
            stage.append(np.full(x.shape, t, dtype=np.int16))
            for n, f in FEATURES.items():
                cols[n].append(f(t, x, y).astype(np.int64))
        self.x, self.y = np.concatenate(xs), np.concatenate(ys)
        self.stage = np.concatenate(stage)
        self.f = {n: np.concatenate(v) for n, v in cols.items()}
        self.fit = self.stage <= L1.FIT


def _rows(cells: Cells, diff: np.ndarray, part: np.ndarray):
    keep = part & (cells.stage >= L1.LATEST_START) if part is cells.fit else part
    full = np.zeros(int(keep.sum()), dtype=np.int64)
    # hash all features into one key to drop repeated rows
    for n in NAMES:
        full = (full * 1000003 + cells.f[n][keep]) % (1 << 61)
    st = cells.stage[keep].astype(np.int64)
    d = diff[keep].astype(np.int64)
    _, idx = np.unique(np.stack([st, full, d]), axis=1, return_index=True)
    return {n: cells.f[n][keep][idx] for n in NAMES}, st[idx], d[idx]


def _key(f, combo):
    key = np.zeros(len(next(iter(f.values()))), dtype=np.int64)
    for n in combo:
        key = key * BASE + f[n]
    return key


def _clash(key: np.ndarray, d: np.ndarray) -> int:
    """How many rows sit under a key that shows both values."""
    u, inv = np.unique(key, return_inverse=True)
    ones = np.bincount(inv, weights=d, minlength=len(u))
    count = np.bincount(inv, minlength=len(u))
    mixed = (ones > 0) & (ones < count)
    return int(count[mixed].sum())


def find_law(cells: Cells, diff: np.ndarray) -> dict | None:
    f_fit, _, d_fit = _rows(cells, diff, cells.fit)  # fitted on stages LATEST_START..FIT
    f_test, _, d_test = _rows(cells, diff, ~cells.fit)
    beam = [()]
    for _level in range(MOST):
        scored = {}
        for combo in beam:
            for n in NAMES:
                if n in combo:
                    continue
                c = tuple(sorted(combo + (n,)))
                if c not in scored:
                    scored[c] = _clash(_key(f_fit, c), d_fit)
        ranked = sorted(scored.items(), key=lambda kv: kv[1])
        exact = [c for c, s in ranked if s == 0]
        for c in exact:
            key = _key(f_fit, c)
            table = {}
            for k, v in zip(key.tolist(), d_fit.tolist(), strict=True):
                table[k] = v
            hk = _key(f_test, c).tolist()
            if all(table.get(k) == v for k, v in zip(hk, d_test.tolist(), strict=True)):
                bits = len(table) + math.log2(math.comb(len(NAMES), len(c)))
                return {
                    "features": list(c),
                    "t0": L1.LATEST_START,
                    "table": {
                        ",".join(str(int(v)) for v in _digits(k, len(c))): int(v) for k, v in table.items()
                    },
                    "bits": round(bits, 1),
                }
        beam = [c for c, _ in ranked[:BEAM]]
    return None


def _digits(k: int, n: int) -> list[int]:
    out = []
    for _ in range(n):
        out.append(k % BASE)
        k //= BASE
    return out[::-1]


def _init():
    global _CELLS
    _CELLS = Cells()


def _work(rule: int):
    return rule, find_law(_CELLS, _CELLS.values(rule))


if __name__ == "__main__":
    from multiprocessing import Pool

    before = json.loads(Path(sys.argv[1]).read_text())
    rules = [int(r) for r, v in before.items() if not v]
    procs = int(sys.argv[3]) if len(sys.argv) > 3 else 10
    out = {}
    with Pool(procs, initializer=_init) as pool:
        for r, law in pool.imap_unordered(_work, rules, chunksize=2):
            out[str(r)] = law
            if law:
                print(f"Rule {r}: {law['features']} ({law['bits']} bits)", flush=True)
            Path(sys.argv[2]).write_text(json.dumps(out, indent=0))
    print(f"L2: a law for {sum(1 for v in out.values() if v)} of {len(out)} rules L left without one")


def first_stage(cells: Cells, diff: np.ndarray, combo: list[str]) -> int:
    """The earliest stage t0 from which the table over `combo` fits every fitted stage."""
    fit = cells.fit
    key = _key({n: cells.f[n][fit] for n in combo}, combo)
    st = cells.stage[fit].astype(np.int64)
    d = diff[fit].astype(np.int64)
    u, inv = np.unique(key, return_inverse=True)
    last = np.full((2, len(u)), -1, dtype=np.int64)
    np.maximum.at(last, (d, inv), st)
    clash = np.minimum(last[0], last[1])
    return int(clash.max()) + 1 if (clash >= 0).any() else 0


def settle(cells: Cells, diff: np.ndarray, combo: list[str]) -> dict | None:
    """The law over `combo` from its earliest stage: the table rebuilt on stages t0..FIT and
    checked again on the held-out stages. None if the held-out stages disagree."""
    t0 = first_stage(cells, diff, combo)
    part = cells.fit & (cells.stage >= t0)
    key = _key({n: cells.f[n][part] for n in combo}, combo).tolist()
    table = dict(zip(key, diff[part].tolist(), strict=True))
    hk = _key({n: cells.f[n][~cells.fit] for n in combo}, combo).tolist()
    if any(table.get(k) != v for k, v in zip(hk, diff[~cells.fit].tolist(), strict=True)):
        return None
    return {
        "features": list(combo),
        "t0": t0,
        "table": {",".join(str(int(v)) for v in _digits(k, len(combo))): int(v) for k, v in table.items()},
        "bits": round(len(table) + math.log2(math.comb(len(NAMES), len(combo))), 1),
    }
