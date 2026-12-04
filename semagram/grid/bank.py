"""The bank: every distinct sequence that expressions of a few node-functions make.

Built once, bottom up by size, and used for every target. Two expressions that make the same
sequence are kept once, the smaller first, which is what keeps the space searchable: 213 million
expressions of 8 nodes are 3 million sequences (research/grid-probe.md).

Each row is an expression's values at n = 0 .. LENGTH - 1 as 64-bit integers. A row may be valid
only on a first stretch (4^n leaves 64 bits at n = 31), so each row carries how far it is good,
rounded down to one of a few lengths (`CUTS`); a row good for fewer than the shortest is dropped.

A target is looked up by its first `SHORTEST` values from some start. Rows are hashed there, so a
look-up is a binary search and not a pass over the bank. What it returns is compared on as much
of the target as each row is good for, and `scan.py` checks the rest in exact arithmetic.

Needs numpy.
"""

from __future__ import annotations

import math
import time
from collections import OrderedDict
from collections.abc import Callable
from dataclasses import dataclass

import numpy as np

from . import nodes as node_functions
from .clock import Clock

LENGTH = 32
CUTS = (8, 12, 16, 24, 32)
SHORTEST = CUTS[0]
LIMIT = 2**62  # values stay below this, so a sum of two never leaves 64 bits
# Sizes are compared as floats before multiplying. This is a little under LIMIT, so rounding cannot
# let one through.
FLOAT_LIMIT = 4.0e18
CHUNK = 200_000  # rows computed at once: about 50 MB of values
MERGE_EVERY = 1_000_000
TABLES_KEPT = 12

_CUT = np.array(CUTS)
_COLUMN = np.arange(LENGTH)
_CUTS_BELOW = _COLUMN[None, :] < _CUT[:, None]  # for each cut, which columns are inside it
# Fixed, so the same bank is built every time.
_WEIGHT = np.random.default_rng(20261204).integers(1, 2**62, size=LENGTH, dtype=np.int64) | 1
_FACTORIAL = np.array([math.factorial(i) for i in range(21)], dtype=np.int64)
_NO_KEYS = np.array([], dtype=np.int64)


def _size(a: np.ndarray) -> np.ndarray:
    return np.abs(a.astype(np.float64))


def _everywhere(a: np.ndarray) -> np.ndarray:
    return np.ones(a.shape, dtype=bool)


def _add(a: np.ndarray, b: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    v = a + b
    return v, np.abs(v) < LIMIT


def _subtract(a: np.ndarray, b: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    v = a - b
    return v, np.abs(v) < LIMIT


def _power(a: np.ndarray, b: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    # A huge exponent is fine for the bases -1, 0 and 1, where only its parity matters.
    exponent = np.where(b > 64, 64 + (b & 1), np.clip(b, 0, None))
    with np.errstate(over="ignore"):
        ok = (b >= 0) & (np.power(_size(a), exponent.astype(np.float64)) < FLOAT_LIMIT)
    return np.power(np.where(ok, a, 0), np.where(ok, exponent, 1)), ok


def _cumsum(a: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    return np.cumsum(a, axis=-1), np.cumsum(_size(a), axis=-1) < FLOAT_LIMIT


# The fast copy of each node in nodes.py: the values, and where they are defined and fit.
FAST: dict[str, Callable[..., tuple[np.ndarray, np.ndarray]]] = {
    "sq": lambda a: (a * a, _size(a) ** 2 < FLOAT_LIMIT),
    "tri": lambda a: (a * (a + 1) // 2, _size(a) * (_size(a) + 1) < FLOAT_LIMIT),
    "half": lambda a: (a // 2, _everywhere(a)),
    "cumsum": _cumsum,
    "pow2": lambda a: (np.left_shift(np.int64(1), np.clip(a, 0, 61)), (a >= 0) & (a <= 61)),
    "fact": lambda a: (_FACTORIAL[np.clip(a, 0, 20)], (a >= 0) & (a <= 20)),
    "+": _add,
    "*": lambda a, b: (a * b, _size(a) * _size(b) < FLOAT_LIMIT),
    "gcd": lambda a, b: (np.gcd(a, b), _everywhere(a) & _everywhere(b)),
    "-": _subtract,
    "//": lambda a, b: (a // np.where(b > 0, b, 1), _everywhere(a) & (b > 0)),
    "%": lambda a, b: (a % np.where(b > 0, b, 1), _everywhere(a) & (b > 0)),
    "pow": _power,
}


@dataclass
class Level:
    """The rows of one size: values, how far each is good (an index into CUTS), and how each was made."""

    values: np.ndarray
    cut: np.ndarray
    op: np.ndarray
    left: np.ndarray
    right: np.ndarray


def _within(sorted_keys: np.ndarray, keys: np.ndarray) -> np.ndarray:
    if len(sorted_keys) == 0:
        return np.zeros(len(keys), dtype=bool)
    at = np.searchsorted(sorted_keys, keys)
    at[at == len(sorted_keys)] = 0
    return sorted_keys[at] == keys


def _merged(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    # A stable sort of two sorted runs is one merge, so this stays cheap as the sets grow.
    return np.sort(np.concatenate([a, b]), kind="stable")


class _Sieve:
    """Keeps the first row of each distinct sequence while the bank is being built.

    For each length in CUTS it remembers the hash of every kept row on that first stretch, so a
    row good for 16 terms is dropped when a row at least as long already says the same there.
    The hashes are held in three sorted sets: the sizes already finished, this size as of the
    last merge, and the rows since, so that adding a chunk never re-sorts the large sets.
    """

    def __init__(self) -> None:
        self.earlier = [_NO_KEYS for _ in CUTS]
        self.current = [_NO_KEYS for _ in CUTS]
        self.recent = [_NO_KEYS for _ in CUTS]
        self.parts: list[tuple] = []
        self.unmerged = 0

    def add(self, values: np.ndarray, ok: np.ndarray, op: int, left: np.ndarray, right: np.ndarray) -> None:
        good = np.where(ok.all(1), LENGTH, ok.argmin(1))  # the first place a row is undefined
        keep = good >= SHORTEST
        if not keep.any():
            return
        values, good, left, right = values[keep], good[keep], left[keep], right[keep]
        cut = np.searchsorted(_CUT, good, side="right") - 1
        values = np.where(_CUTS_BELOW[cut], values, 0)
        hashes = np.cumsum(values * _WEIGHT, axis=1)[:, _CUT - 1]  # wraps around, as a hash may
        own = hashes[np.arange(len(values)), cut]
        new = np.ones(len(values), dtype=bool)
        for j in range(len(CUTS)):
            at = cut == j
            if at.any():
                seen = _within(self.earlier[j], own[at]) | _within(self.current[j], own[at])
                new[at] = ~(seen | _within(self.recent[j], own[at]))
        rows = np.flatnonzero(new)
        _, first = np.unique(own[rows] * 8 + cut[rows], return_index=True)
        rows = rows[first]
        if len(rows) == 0:
            return
        cut, hashes = cut[rows], hashes[rows]
        ops = np.full(len(rows), op, dtype=np.int8)
        self.parts.append((values[rows], cut.astype(np.int8), ops, left[rows], right[rows]))
        for j in range(len(CUTS)):
            self.recent[j] = np.union1d(self.recent[j], hashes[cut >= j, j])
        self.unmerged += len(rows)
        if self.unmerged > MERGE_EVERY:
            self._merge()

    def _merge(self) -> None:
        self.current = [_merged(c, r) for c, r in zip(self.current, self.recent, strict=True)]
        self.recent = [_NO_KEYS for _ in CUTS]
        self.unmerged = 0

    def finish(self) -> Level:
        """The size just built, as one block; its hashes join the finished sizes."""
        self._merge()
        total = sum(len(part[0]) for part in self.parts)
        values = np.empty((total, LENGTH), dtype=np.int64)
        cut, op = np.empty(total, dtype=np.int8), np.empty(total, dtype=np.int8)
        left, right = np.empty(total, dtype=np.int32), np.empty(total, dtype=np.int32)
        at = 0
        # Copy part by part and let each go, so the block is never held twice.
        while self.parts:
            p_values, p_cut, p_op, p_left, p_right = self.parts.pop(0)
            end = at + len(p_values)
            values[at:end], cut[at:end], op[at:end] = p_values, p_cut, p_op
            left[at:end], right[at:end] = p_left, p_right
            at = end
        self.earlier = [_merged(e, c) for e, c in zip(self.earlier, self.current, strict=True)]
        self.current = [_NO_KEYS for _ in CUTS]
        return Level(values, cut, op, left, right)


class Bank:
    def __init__(self, node_list: list[node_functions.Node], levels: list[Level]):
        self.nodes = node_list
        self.levels = levels
        self.starts = np.cumsum([0] + [len(lv.values) for lv in levels])
        self._tables: OrderedDict[int, tuple[np.ndarray, np.ndarray]] = OrderedDict()
        self._compared: dict[int, list[int]] = {}
        self.clock = Clock()  # a run may hand in its own, to see the look-ups beside the rest
        self.build_seconds: list[float] = []  # how long each size took to build, from 1 node up

    def __len__(self) -> int:
        return int(self.starts[-1])

    @property
    def depth(self) -> int:
        return len(self.levels)

    def sizes(self) -> list[int]:
        """How many distinct sequences each size added."""
        return [len(lv.values) for lv in self.levels]

    def nbytes(self) -> dict[str, int]:
        """The memory the bank holds: its rows, and the look-up tables kept for the starts in use."""
        rows = sum(a.nbytes for lv in self.levels for a in (lv.values, lv.cut, lv.op, lv.left, lv.right))
        tables = sum(k.nbytes + r.nbytes for k, r in self._tables.values())
        return {"rows": int(rows), "tables": int(tables)}

    def _place(self, row: int) -> tuple[Level, int]:
        size = int(np.searchsorted(self.starts, row, side="right")) - 1
        return self.levels[size], row - int(self.starts[size])

    def nodes_in(self, row: int) -> int:
        return int(np.searchsorted(self.starts, row, side="right"))

    def tree(self, row: int) -> tuple:
        """The expression that made a row, as nodes.py writes expressions."""
        level, i = self._place(row)
        node = self.nodes[int(level.op[i])]
        if node.arity == 0:
            return (node.name,)
        if node.arity == 1:
            return (node.name, self.tree(int(level.left[i])))
        return (node.name, self.tree(int(level.left[i])), self.tree(int(level.right[i])))

    def _table(self, start: int) -> tuple[np.ndarray, np.ndarray]:
        """Every row good for `SHORTEST` terms from `start`, sorted by its hash on them."""
        if start in self._tables:
            self._tables.move_to_end(start)
            return self._tables[start]
        with self.clock.stage("bank: sort a look-up table for a start not kept"):
            return self._new_table(start)

    def _new_table(self, start: int) -> tuple[np.ndarray, np.ndarray]:
        weight = _WEIGHT[start : start + SHORTEST]
        keys, rows = [], []
        for level, base in zip(self.levels, self.starts, strict=False):
            good = np.flatnonzero(_CUT[level.cut] >= start + SHORTEST)
            for lo in range(0, len(good), 1_000_000):
                part = good[lo : lo + 1_000_000]
                keys.append((level.values[part, start : start + SHORTEST] * weight).sum(1))
                rows.append((part + int(base)).astype(np.int32))
        all_keys = np.concatenate(keys) if keys else _NO_KEYS
        all_rows = np.concatenate(rows) if rows else np.array([], dtype=np.int32)
        order = np.argsort(all_keys, kind="stable")
        self._tables[start] = (all_keys[order], all_rows[order])
        if len(self._tables) > TABLES_KEPT:
            self._tables.popitem(last=False)
        return self._tables[start]

    def compared(self, start: int) -> list[int]:
        """How many rows of at most 1, 2, ... nodes a look-up from this start is held against."""
        if start < 0 or start + SHORTEST > LENGTH:
            return [0] * self.depth
        if start not in self._compared:
            sizes = np.searchsorted(self.starts, self._table(start)[1], side="right") - 1
            self._compared[start] = np.cumsum(np.bincount(sizes, minlength=self.depth)).tolist()
        return self._compared[start]

    def candidates(self, start: int, window: list[int], limit: int = 40) -> list[int]:
        """Rows that agree with `window` (the values from n = start), smallest expression first.

        A row is compared on as much of the window as it is good for and as fits in 64 bits, and
        on at least the first `SHORTEST` values; the caller checks the rest exactly.
        """
        if start < 0 or start + SHORTEST > LENGTH or len(window) < SHORTEST:
            return []
        fits = 0
        while fits < min(len(window), LENGTH - start) and abs(window[fits]) < LIMIT:
            fits += 1
        if fits < SHORTEST:
            return []
        keys, rows = self._table(start)
        with self.clock.stage("bank: look-ups"):
            return self._matching(start, window[:fits], keys, rows, limit)

    def _matching(
        self, start: int, window: list[int], keys: np.ndarray, rows: np.ndarray, limit: int
    ) -> list[int]:
        fits = len(window)
        target = np.array(window, dtype=np.int64)
        key = (target[:SHORTEST] * _WEIGHT[start : start + SHORTEST]).sum()
        lo, hi = np.searchsorted(keys, key, side="left"), np.searchsorted(keys, key, side="right")
        found = np.sort(rows[lo:hi]).astype(np.int64)
        out: list[int] = []
        for size, level in enumerate(self.levels):
            inside = found[(found >= self.starts[size]) & (found < self.starts[size + 1])] - int(
                self.starts[size]
            )
            if len(inside) == 0:
                continue
            beyond = _COLUMN[:fits] >= (_CUT[level.cut[inside]] - start)[:, None]
            same = ((level.values[inside, start : start + fits] == target) | beyond).all(1)
            out.extend(int(r) + int(self.starts[size]) for r in inside[same])
            if len(out) >= limit:
                break
        return out[:limit]

    def agreement(self, start: int, window: list[int]) -> float:
        """The largest share of the window that any one row gets right: how close the bank comes."""
        length = min(len(window), LENGTH - start)
        if start < 0 or length < SHORTEST or any(abs(v) >= LIMIT for v in window[:length]):
            return 0.0
        target = np.array(window[:length], dtype=np.int64)
        best = 0
        for level in self.levels:
            good = np.flatnonzero(_CUT[level.cut] >= start + length)
            for lo in range(0, len(good), 500_000):
                part = good[lo : lo + 500_000]
                same = (level.values[part, start : start + length] == target).sum(1)
                best = max(best, int(same.max(initial=0)))
        return best / length


def build(
    depth: int, names: tuple[str, ...] | list[str] | None = None, report: Callable[[str], None] | None = None
) -> Bank:
    """The bank of every expression of up to `depth` nodes over the chosen node-functions."""
    began = time.perf_counter()
    node_list = node_functions.pick(names)
    index = {node.name: i for i, node in enumerate(node_list)}
    sieve = _Sieve()
    levels: list[Level] = []
    starts = [0]
    nothing = np.zeros(1, dtype=np.int32)
    for node in node_list:
        if node.arity == 0:
            row = np.array([node.exact(LENGTH)], dtype=np.int64)
            sieve.add(row, _everywhere(row), index[node.name], nothing, nothing)
    levels.append(sieve.finish())
    starts.append(len(levels[0].values))
    seconds = [time.perf_counter() - began]
    for size in range(2, depth + 1):
        began = time.perf_counter()
        inner = levels[size - 2]
        for node in node_list:
            if node.arity != 1:
                continue
            for lo in range(0, len(inner.values), CHUNK):
                a = inner.values[lo : lo + CHUNK]
                values, ok = FAST[node.name](a)
                ok = ok & _CUTS_BELOW[inner.cut[lo : lo + CHUNK]]
                left = (starts[size - 2] + np.arange(lo, lo + len(a))).astype(np.int32)
                sieve.add(values, ok, index[node.name], left, np.zeros(len(a), dtype=np.int32))
        for i in range(1, size - 1):
            j = size - 1 - i
            for node in node_list:
                if node.arity != 2 or (node.commutative and i > j):
                    continue
                _pairs(
                    sieve,
                    node.name,
                    index[node.name],
                    levels[i - 1],
                    starts[i - 1],
                    levels[j - 1],
                    starts[j - 1],
                )
        levels.append(sieve.finish())
        starts.append(starts[-1] + len(levels[-1].values))
        seconds.append(time.perf_counter() - began)
        if report:
            report(
                f"{size} nodes: {len(levels[-1].values):,} new sequences, {starts[-1]:,} in all "
                f"({seconds[-1]:.1f} s)"
            )
    out = Bank(node_list, levels)
    out.build_seconds = seconds
    return out


def _pairs(sieve: _Sieve, name: str, op: int, a: Level, a_base: int, b: Level, b_base: int) -> None:
    """Every row of `a` against every row of `b`, a few rows of `a` at a time."""
    if len(a.values) == 0 or len(b.values) == 0:
        return
    b_good = _CUT[b.cut]
    b_rows = (b_base + np.arange(len(b.values))).astype(np.int32)
    step = max(1, CHUNK // len(b.values))
    for lo in range(0, len(a.values), step):
        a_part = a.values[lo : lo + step]
        values, ok = FAST[name](a_part[:, None, :], b.values[None, :, :])
        good = np.minimum(_CUT[a.cut[lo : lo + step]][:, None], b_good[None, :])
        ok = ok & (good[..., None] > _COLUMN)
        left = np.repeat((a_base + np.arange(lo, lo + len(a_part))).astype(np.int32), len(b.values))
        sieve.add(values.reshape(-1, LENGTH), ok.reshape(-1, LENGTH), op, left, np.tile(b_rows, len(a_part)))
