"""The grid's blind test, G0: can it find a formula it was not told?

For every item of the answer key (`key.py`) the grid is shown the first two thirds of the terms.
The test asks whether the entry's conjectured formula, or one equal to it, is among the grid's
five strongest groups of hits, and whether scrambled copies of the same terms raise any strong
hit at all. The bars were set in walkthrough S6 before any of this ran, and are written here.

"Equal" is judged on what the grid never saw: a hit must foretell every known term it claims,
the held-out third included, and then agree with the entry's formula for twenty terms more.

The results are plain data; `report.py` writes them out.

A miss is not left as a number. Each one is given a reason, and where more terms would have been
enough, how many. Two more things are measured beside the verdict and decide nothing: the bar by
size (`scan.py`), and whether coming close to a bank sequence without matching it is a signal.
Both come from the maintainer's notes on S6.

Needs numpy, through the bank.
"""

from __future__ import annotations

import math
import statistics
from collections import Counter
from collections.abc import Callable

from .. import oeis
from . import evidence
from .bank import SHORTEST, Bank
from .scan import Hit, Scan, scan

# Walkthrough S6, step 4, answered on 4 Dec 2026 before the first run.
BARS = {"recall": 40.0, "scrambled": 0, "margin": 10.0, "nodes": 9, "copies": 1000}
FEWEST_TERMS = 12  # S6, step 3: shorter entries are left out
TOP = 5
AHEAD = 20
MOST_TERMS = 90  # how far a formula is carried on when asking "would more terms have been enough?"
CLOSENESS_WINDOW = 16
CLOSENESS_TARGETS = 60  # a pass over the whole bank for each: enough to see a gap, cheap enough to run

LATE = "the formula starts to hold where the shown terms end"
LITTLE = "too little in the shown terms: no pattern on them could pass the bar"
RANKED = "found and strong, but not among the first five groups"
WEAK = "found, but under the bar"
MORE = "a recurrence shows once more terms are shown"
NONE = "no rule in reach: no recurrence up to order 12 and no expression in the bank"


def split(item: dict) -> tuple[dict[int, int], dict[int, int]]:
    """The known terms, and the first two thirds of them: what the grid is shown."""
    first = item["first"]
    known = {first + i: v for i, v in enumerate(item["terms"])}
    shown = math.ceil(2 * len(known) / 3)
    return known, {n: known[n] for n in range(first, first + shown)}


def carried_on(item: dict, known: dict[int, int], ahead: int) -> dict[int, int]:
    """The terms the entry's formula stands behind: the known ones from where it holds, and `ahead` more."""
    tree = oeis.parse(item["formula"])
    series = dict(known)
    n = max(known) + 1
    for _ in range(ahead):
        try:
            value = oeis.evaluate(tree, n, lambda k: series[k])
        except (KeyError, oeis.UnparsedError, ZeroDivisionError, OverflowError):
            break  # the formula needs a term nobody knows, or leaves what the reader computes
        if value.denominator != 1:
            break
        series[n] = int(value)
        n += 1
    start = min(known) if item.get("from") is None else item["from"]
    return {n: v for n, v in series.items() if n >= start}


def says(hit: Hit, truth: dict[int, int], last_shown: int, last_known: int) -> bool:
    """Does the hit describe the same sequence as the formula, on terms the grid never saw?"""
    if hit.predicted is None:
        return False
    claimed = [n for n in truth if n >= hit.start]
    unseen = [n for n in claimed if n > last_shown and n in hit.predicted]
    if not unseen or any(n not in hit.predicted for n in claimed if n <= last_known):
        return False
    return all(hit.predicted[n] == truth[n] for n in claimed if n in hit.predicted)


def outcome(
    found: Scan,
    truth: dict[int, int],
    last_shown: int,
    last_known: int,
    deepest: int | None = None,
    kinds: tuple[str, ...] = ("bank", "recurrence"),
    by_size: bool = False,
) -> str:
    """found (among the five strongest), ranked (strong, but further down), weak (under the bar) or missed.

    `deepest` and `kinds` ask what a smaller grid would have found: a bank of at most that many
    nodes, or one scorer alone, each against the bar its own smaller search sets. `by_size` uses
    the bar by size in place of the one bar.
    """
    kept = [
        h
        for h in found.hits
        if h.kind in kinds and (h.kind != "bank" or deepest is None or h.nodes <= deepest)
    ]
    smaller = Scan(
        kept,
        found.bank_rows if "bank" in kinds else [],
        found.recurrences if "recurrence" in kinds else 0,
        found.margin,
    )
    groups = smaller.groups(last_shown)
    strong = [g for g in groups if smaller.is_strong(g, by_size, deepest)]
    right = [g for g in groups if any(says(h, truth, last_shown, last_known) for h in g.hits)]
    if not right:
        return "missed"
    places = [strong.index(g) for g in right if g in strong]
    if not places:
        return "weak"
    return "found" if min(places) < TOP else "ranked"


def first_guess(found: Scan, known: dict[int, int], last_shown: int) -> bool | None:
    """If the strongest group describes the whole sequence: did it foretell every held-out term?"""
    strong = found.strong(last_shown)
    if not strong or not strong[0].best.generative:
        return None
    predicted = strong[0].best.predicted or {}
    return all(predicted.get(n) == v for n, v in known.items() if n > last_shown)


def terms_needed(item: dict, known: dict[int, int], shown: int, bar: float) -> int | None:
    """The fewest terms at which the recurrence scorer finds the formula over the same bar; None if never."""
    long = carried_on(item, known, MOST_TERMS)
    series = {**known, **long}
    first, last = min(series), max(series)
    for count in range(shown + 2, last - first + 1, 2):
        sub = {n: series[n] for n in range(first, first + count)}
        groups = scan(sub, None, ahead=6).groups(max(sub))
        if any(g.bits >= bar and any(says(h, long, max(sub), max(sub)) for h in g.hits) for g in groups):
            return count
    return None


def why_not(
    item: dict, known: dict[int, int], train: dict[int, int], found: Scan, result: str
) -> tuple[str, int | None]:
    """A reason for anything short of found, and the number of terms that would have been enough."""
    holds_from = item.get("from")
    if holds_from is not None and sum(n >= holds_from for n in train) < SHORTEST:
        return LATE, None
    values = [train[n] for n in sorted(train)]
    if evidence.bits(values, evidence.pools(train).get("t(n)", [])) < found.bar:
        return LITTLE, None
    if result == "ranked":
        return RANKED, None
    need = terms_needed(item, known, len(train), found.bar)
    if result == "weak":
        return WEAK, need
    return (MORE, need) if need is not None else (NONE, None)


def run(
    key: dict, bank: Bank, report: Callable[[str], None] | None = None, copies_wanted: int | None = None
) -> dict:
    """The whole test, as plain data. `copies_wanted` is the number of scrambled copies, S6's unless given."""
    say = report or (lambda _: None)
    included = [item for item in key["items"] if len(item["terms"]) >= FEWEST_TERMS]
    depths = list(range(3, bank.depth + 1))
    rows, tally, reasons = [], Counter(), Counter()
    by_depth: Counter = Counter()
    count: Counter = Counter()
    for i, item in enumerate(included):
        known, train = split(item)
        last_shown, last_known = max(train), max(known)
        truth = carried_on(item, known, AHEAD)
        found = scan(train, bank, ahead=len(known) - len(train) + AHEAD, margin=BARS["margin"])
        result = outcome(found, truth, last_shown, last_known)
        tally[result] += 1
        for depth in depths:
            by_depth[depth] += outcome(found, truth, last_shown, last_known, deepest=depth) == "found"
        count["bank alone"] += outcome(found, truth, last_shown, last_known, kinds=("bank",)) == "found"
        count["recurrence alone"] += (
            outcome(found, truth, last_shown, last_known, kinds=("recurrence",)) == "found"
        )
        count["by size"] += outcome(found, truth, last_shown, last_known, by_size=True) == "found"
        guess = first_guess(found, known, last_shown)
        if guess is not None:
            count["guesses"] += 1
            count["guesses right"] += guess
        reason, need = ("", None) if result == "found" else why_not(item, known, train, found, result)
        if reason:
            reasons[reason] += 1
        strong = found.strong(last_shown)
        rows.append(
            {
                "a": item["a"],
                "kind": item["kind"],
                "text": item["text"],
                "formula": item["formula"],
                "terms": len(known),
                "shown": len(train),
                "outcome": result,
                "reason": reason,
                "terms_needed": need,
                "strongest": strong[0].best.text if strong else "",
                "bits": round(strong[0].bits, 1) if strong else 0.0,
                "bar": round(found.bar, 1),
                "first_guess": guess,
            }
        )
        if (i + 1) % 25 == 0:
            say(f"key: {i + 1} of {len(included)} scanned, {tally['found']} found")

    wanted = BARS["copies"] if copies_wanted is None else copies_wanted
    copies_each = math.ceil(wanted / max(len(included), 1))
    closest = closest_by_size = -math.inf
    for i, item in enumerate(included):
        _, train = split(item)
        for c in range(copies_each):
            mixed = evidence.scramble(train, 1000 + c)
            found = scan(mixed, bank, ahead=0, margin=BARS["margin"])
            count["copies"] += 1
            count["alarms"] += bool(found.strong(max(mixed)))
            count["alarms by size"] += bool(found.strong(max(mixed), by_size=True))
            for hit in found.hits:
                closest = max(closest, hit.bits - found.bar)
                closest_by_size = max(closest_by_size, hit.bits - found.bar_for(hit))
        if (i + 1) % 50 == 0:
            say(f"scrambled: {count['copies']} copies, {count['alarms']} with a strong hit")

    of = len(included)
    kinds = sorted({r["kind"] for r in rows})

    def gap(value: float) -> float | None:
        return None if value == -math.inf else round(value, 1)

    return {
        "key": {"source": key.get("source", ""), "items": len(key["items"]), "included": of},
        "bank": {
            "depth": bank.depth,
            "rows": len(bank),
            "sizes": bank.sizes(),
            "nodes": [n.name for n in bank.nodes],
        },
        "bars": BARS,
        "found": tally["found"],
        "recall": round(100 * tally["found"] / of, 1) if of else 0.0,
        "outcomes": dict(tally),
        "by_depth": {str(d): by_depth[d] for d in depths},
        "bank_alone": count["bank alone"],
        "recurrence_alone": count["recurrence alone"],
        "by_kind": {
            k: {
                "found": sum(r["outcome"] == "found" for r in rows if r["kind"] == k),
                "of": sum(r["kind"] == k for r in rows),
            }
            for k in kinds
        },
        "reasons": dict(reasons),
        "first_guess": {"made": count["guesses"], "right": count["guesses right"]},
        "scrambled": {"copies": count["copies"], "strong": count["alarms"], "closest": gap(closest)},
        "by_size": {
            "found": count["by size"],
            "strong_on_scrambled": count["alarms by size"],
            "closest": gap(closest_by_size),
        },
        "closeness": _closeness(included, bank, say),
        "items": rows,
    }


def _closeness(included: list[dict], bank: Bank, say: Callable[[str], None]) -> dict:
    """How much of a target's start the nearest bank sequence gets right, beside a scrambled copy's.

    Asked only of targets the bank does not match outright, where "close" could be a signal of
    its own, and of a spread of them, since each costs a pass over the whole bank.
    """
    unmatched = []
    for item in included:
        _, train = split(item)
        values = [train[n] for n in sorted(train)][:CLOSENESS_WINDOW]
        if len(values) >= SHORTEST and not bank.candidates(item["first"], values):
            unmatched.append((item, train, values))
    step = math.ceil(len(unmatched) / CLOSENESS_TARGETS) or 1
    real, mixed = [], []
    for item, train, values in unmatched[::step]:
        copy = evidence.scramble(train, 7)
        real.append(bank.agreement(item["first"], values))
        mixed.append(bank.agreement(item["first"], [copy[n] for n in sorted(copy)][: len(values)]))
        if len(real) % 20 == 0:
            say(f"closeness: {len(real)} targets measured")
    if not real:
        return {"targets": 0}
    return {
        "targets": len(real),
        "real_median": round(statistics.median(real), 3),
        "scrambled_median": round(statistics.median(mixed), 3),
        "real_closer": sum(a > b for a, b in zip(real, mixed, strict=True)),
        "scrambled_closer": sum(b > a for a, b in zip(real, mixed, strict=True)),
    }


def verdict(results: dict) -> str:
    """H16's status by the bars: supported only if both hold."""
    ok = results["recall"] >= BARS["recall"] and results["scrambled"]["strong"] <= BARS["scrambled"]
    return "supported" if ok else "refuted"
