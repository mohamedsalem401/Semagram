"""The answer keys for the grid's blind tests: OEIS formulas that hold, with their terms.

`oeis.py` reads every formula the OEIS states and tests the ones that parse as plain arithmetic
against the entry's own terms. A key keeps those that agree with every known term; for each, the
grid is shown the first two thirds of the terms and asked to find the formula without being told.

- **G0's key** (`research/grid-key.json`, walkthrough S6, step 3): every OEIS conjecture that is
  such a formula.
- **G1's key** (`research/grid-key-g1.json`, planned in research/grid-g1-plan.md before G1 ran):
  formulas the OEIS states as known, from entries outside G0's key, so the grid's scoring was not
  shaped on them. Drawn to look like G0's key: entries not defined by a formula of their own (so
  the name does not hand the formula over), one formula each, the same mix of closed forms,
  recurrences and generating functions, and a fixed seed.

From G1 on, an item counts only if its formula holds on at least `FEWEST_TERMS` of the terms the
grid is shown: S6's rule of twelve terms, applied to the terms where the formula holds rather than
to the entry. G0 applied it to the entry, and 28 of its items held on fewer than eight shown terms
(five on none), which no method could find.

The keys keep the terms themselves, so the tests run without the OEIS download. Data: OEIS,
CC BY-SA 4.0; each item cites its entry.
"""

from __future__ import annotations

import json
import math
import random
from collections import Counter
from pathlib import Path

from .. import oeis, paths

FEWEST_TERMS = 12  # S6, step 3
G1_SIZE = 600
G1_SEED = 20261205
G1_DEFINITIONS = ("other", "counting", "other formula")  # every entry in G0's key is one of these
KINDS = ("closed form", "recurrence", "generating function")


def path(test: str = "g0") -> Path:
    name = "grid-key.json" if test == "g0" else f"grid-key-{test}.json"
    return paths.root() / "research" / name


def shown_count(known: int) -> int:
    """How many of the known terms the grid is shown: the first two thirds."""
    return math.ceil(2 * known / 3)


def holds_on_shown(item: dict) -> int:
    """How many of the shown terms the formula holds on."""
    shown = shown_count(len(item["terms"]))
    start = item["first"] if item.get("from") is None else item["from"]
    return sum(n >= start for n in range(item["first"], item["first"] + shown))


def eligible(item: dict) -> bool:
    """Does the item count, from G1 on: does its formula hold on enough of the shown terms?"""
    return len(item["terms"]) >= FEWEST_TERMS and holds_on_shown(item) >= FEWEST_TERMS


def _item(c: dict, known: dict[int, int]) -> dict:
    first = min(known)
    return {
        "a": c["a"],
        "name": c["name"],
        "text": c["text"],
        "kind": c["kind"],
        "formula": c["formula"],
        "from": c["test"].get("from"),
        "first": first,
        "terms": [known[n] for n in range(first, first + len(known))],
    }


def items(entries: list[dict]) -> list[dict]:
    """G0's key: one item per tested conjecture, with the entry, the claim, its formula and the terms."""
    out = []
    for entry in entries:
        known = oeis.terms(entry)
        if not known:
            continue
        out += [_item(c, known) for c in oeis.conjectures(entry) if c["test"]["result"] == "tested"]
    return sorted(out, key=lambda item: (item["a"], item["formula"]))


def quotas(first_key: list[dict], size: int) -> dict[str, int]:
    """How many of each kind G1 draws: G0's mix of kinds, scaled to `size` by largest remainders."""
    mix = Counter(item["kind"] for item in first_key if item["kind"] in KINDS)
    total = sum(mix.values())
    exact = {k: size * mix[k] / total for k in KINDS}
    out = {k: int(exact[k]) for k in KINDS}
    for k in sorted(KINDS, key=lambda k: -(exact[k] - out[k]))[: size - sum(out.values())]:
        out[k] += 1
    return out


def second_items(entries: list[dict], first_key: list[dict]) -> list[dict]:
    """G1's key, drawn as the module docstring says."""
    rng = random.Random(G1_SEED)
    taken = {item["a"] for item in first_key}
    pools: dict[str, list[dict]] = {k: [] for k in KINDS}
    for entry in entries:
        a = f"A{int(entry['number']):06d}"
        if a in taken or "dead" in entry.get("keyword", ""):
            continue
        if oeis.definition_kind(entry.get("name", "")) not in G1_DEFINITIONS:
            continue
        known = oeis.terms(entry)
        if len(known) < FEWEST_TERMS:
            continue
        tested = [c for c in oeis.formulas(entry) if c["test"]["result"] == "tested" and c["kind"] in KINDS]
        candidates = [item for item in (_item(c, known) for c in tested) if eligible(item)]
        if candidates:
            pick = rng.choice(candidates)
            pools[pick["kind"]].append(pick)
    out = []
    for kind, wanted in quotas(first_key, G1_SIZE).items():
        out += rng.sample(pools[kind], min(wanted, len(pools[kind])))
    return sorted(out, key=lambda item: (item["a"], item["formula"]))


def write(entries: list[dict], source: str, test: str = "g0") -> dict:
    chosen = items(entries) if test == "g0" else second_items(entries, read("g0")["items"])
    key = {"source": source, "license": oeis.LICENSE, "items": chosen}
    if test != "g0":
        key["drawn"] = {"size": G1_SIZE, "seed": G1_SEED, "definitions": list(G1_DEFINITIONS)}
    paths.write_atomic(path(test), json.dumps(key, ensure_ascii=False, indent=1) + "\n")
    return key


class NoKeyError(FileNotFoundError):
    pass


def read(test: str = "g0") -> dict:
    if not path(test).exists():
        how = "python -m semagram grid key" + ("" if test == "g0" else f" --{test}")
        raise NoKeyError(f"no answer key at {path(test)}. Write it once: {how}")
    return json.loads(path(test).read_text(encoding="utf-8"))
