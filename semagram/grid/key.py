"""The answer key for the grid's blind test: OEIS conjectures that are formulas and hold.

`oeis.py` already reads every conjecture in the OEIS and tests the ones that parse as plain
arithmetic against the entry's own terms. Those that agree with every known term are the key
(walkthrough S6, step 3): for each, the grid is shown the first two thirds of the terms and asked
to find the formula without being told.

The key keeps the terms themselves, so the test runs without the OEIS download. Data: OEIS,
CC BY-SA 4.0; each item cites its entry.
"""

from __future__ import annotations

import json
from pathlib import Path

from .. import oeis, paths


def path() -> Path:
    return paths.root() / "research" / "grid-key.json"


def items(entries: list[dict]) -> list[dict]:
    """One item per tested conjecture: the entry, the claim, its formula, and the known terms."""
    out = []
    for entry in entries:
        known = oeis.terms(entry)
        if not known:
            continue
        first = min(known)
        for c in oeis.conjectures(entry):
            if c["test"]["result"] != "tested":
                continue
            out.append(
                {
                    "a": c["a"],
                    "name": c["name"],
                    "text": c["text"],
                    "kind": c["kind"],
                    "formula": c["formula"],
                    "from": c["test"].get("from"),
                    "first": first,
                    "terms": [known[n] for n in range(first, first + len(known))],
                }
            )
    return sorted(out, key=lambda item: (item["a"], item["formula"]))


def write(entries: list[dict], source: str) -> dict:
    key = {"source": source, "license": oeis.LICENSE, "items": items(entries)}
    paths.write_atomic(path(), json.dumps(key, ensure_ascii=False, indent=1) + "\n")
    return key


class NoKeyError(FileNotFoundError):
    pass


def read() -> dict:
    if not path().exists():
        raise NoKeyError(f"no answer key at {path()}. Write it once: python -m semagram grid key")
    return json.loads(path().read_text(encoding="utf-8"))
