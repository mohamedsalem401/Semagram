"""Beyond tables, in research/grid-proofs.md: is a rule's picture a digit automaton?

A picture d(t, x, y) (the cell, compared with the background) is 2-automatic when a finite
automaton reading the binary digits of t, x and y gives d. Then its 2-kernel is finite: the
pictures d(2^k t + a, 2^k x + b, 2^k y + c), over every k and every offset 0 <= a, b, c < 2^k, take
only finitely many values. This counts the distinct ones, cut to t, x, y < 12 in the quadrant
x, y >= 0, at k = 2, 3 and 4. A count that stops growing marks the rule automatic; one that grows
about eightfold per level (all 8^k offsets distinct) marks it explosive.

This is exploratory, added after T4 failed. It holds no bar of the plan.
Run: python research/grid-proofs-kernel.py [procs]   (writes research/grid-proofs-kernel.json)
"""

from __future__ import annotations

import importlib.util
import json
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
_spec = importlib.util.spec_from_file_location("gpca", ROOT / "research" / "grid-proofs-ca.py")
L1 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(L1)

WINDOW, LEVELS = 12, (2, 3, 4)


def kernel_counts(rule: int) -> tuple[int, list[int]]:
    """The number of distinct windows of the 2-kernel at each level."""
    last = 2 ** LEVELS[-1] * (WINDOW + 1)
    stages = L1.run(rule, last)
    r = last + 3
    quadrant = slice(r, r + last + 1)
    d = np.stack([s[quadrant, quadrant] ^ L1.background(rule, t) for t, s in enumerate(stages)])
    idx = np.arange(WINDOW)
    counts = []
    for k in LEVELS:
        s = 2**k
        seen = {
            d[np.ix_(s * idx + a, s * idx + b, s * idx + c)].tobytes()
            for a in range(s)
            for b in range(s)
            for c in range(s)
        }
        counts.append(len(seen))
    return rule, counts


def kind(counts: list[int]) -> str:
    if counts[-1] == counts[-2]:
        return "automatic"
    return "explosive" if counts[-1] >= 4 * counts[-2] else "growing slowly"


if __name__ == "__main__":
    from multiprocessing import Pool

    procs = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    with Pool(procs) as pool:
        out = dict(pool.imap_unordered(kernel_counts, range(1024), chunksize=4))
    result = {str(r): {"counts": out[r], "kind": kind(out[r])} for r in sorted(out)}
    path = ROOT / "research" / "grid-proofs-kernel.json"
    path.write_bytes((json.dumps(result, indent=0) + "\n").encode("utf-8"))
    kinds = [v["kind"] for v in result.values()]
    print({k: kinds.count(k) for k in sorted(set(kinds))})
