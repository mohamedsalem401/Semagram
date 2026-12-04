"""The grid's blind tests: can it find a formula it was not told?

For every item of an answer key (`key.py`) the grid is shown the first two thirds of the terms.
The test asks whether the entry's formula, or one equal to it, is among the grid's five strongest
groups of hits, and whether scrambled copies of the same terms raise any strong hit at all.

"Equal" is judged on what the grid never saw: a hit must foretell every known term it claims,
the held-out third included, and then agree with the entry's formula for twenty terms more.

- **G0** (walkthrough S6) weighed hits against shuffled copies and held every hit to the size of
  the whole search. research/grid-g0.md is its record, from that scoring.
- **G1** (research/grid-g1-plan.md, written and committed before it ran) weighs hits as
  compression: the bits a hit saves against what it costs to say (`evidence.py`, `lengths.py`).
  It is judged on its own key, drawn from formulas the scoring was not shaped on. Run on G0's key
  it is practice, and decides nothing.

The bars below were set in that plan before G1 ran. The results are plain data; `report.py`
writes them out. A miss is not left as a number: each is given a reason, and where more terms
would have been enough, how many. Where the time goes is measured too (`clock.py`). Whether coming
close to a bank sequence is a signal (H19) is measured beside the verdict and decides nothing.

Needs numpy, through the bank.
"""

from __future__ import annotations

import math
import statistics
import time
from collections import Counter
from collections.abc import Callable

from .. import oeis
from . import evidence, lengths
from .bank import SHORTEST, Bank
from .clock import Clock, peak_memory
from .key import FEWEST_TERMS, eligible, shown_count
from .scan import Hit, Scan, most_saved, scan

# Set in research/grid-g1-plan.md before G1 ran, from the plan the maintainer accepted on 5 Dec 2026.
BARS = {
    "recall": 40.0,  # S6's: the formula among the five strongest groups, share of the counted items
    "scrambled": 0,  # strong hits allowed on the scrambled copies
    "copies": 1000,
    "first_guess": 95.0,  # share right on the held-out terms, when the strongest group is the whole sequence
    "margin": 10.0,  # bits a hit must save beyond its own length
    "nodes": 9,
}
TESTS = {"g1": "grid-g1", "g0": "grid-g1-on-g0"}  # the key a run reads, and the report it writes
TOP = 5
AHEAD = 20
MOST_TERMS = 90  # how far a formula is carried on when asking "would more terms have been enough?"
CLOSENESS_WINDOW = 16
CLOSENESS_TARGETS = 60  # a pass over the whole bank for each: enough to see a gap, cheap enough to run
SLOWEST = 5  # targets named in the timing

LITTLE = "too little in the shown terms: no pattern could save its own length and the margin"
RANKED = "found and strong, but not among the first five groups"
WEAK = "found, but it saves too little beyond its length"
MORE = "a recurrence shows once more terms are shown"
NONE = "no rule in reach: no recurrence up to order 12 and no expression in the bank"
SHORTEST_PATTERN = lengths.length(lengths.Pattern("recurrence", 0, lag=1, order=1, pairs=1))


def split(item: dict) -> tuple[dict[int, int], dict[int, int]]:
    """The known terms, and the first two thirds of them: what the grid is shown."""
    first = item["first"]
    known = {first + i: v for i, v in enumerate(item["terms"])}
    shown = shown_count(len(known))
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
) -> str:
    """found (among the five strongest), ranked (strong, but further down), weak (too little saved) or missed.

    `deepest` and `kinds` ask what a smaller grid would have found: a bank of at most that many
    nodes, or one scorer alone. The lengths do not change with the grid, except the flat scaler's,
    which counts the bank up to `deepest`.
    """
    kept = [
        h
        for h in found.hits
        if h.kind in kinds and (h.kind != "bank" or deepest is None or h.nodes <= deepest)
    ]
    smaller = Scan(kept, found.margin)
    groups = smaller.groups(last_shown, deepest)
    strong = [g for g in groups if smaller.is_strong(g, deepest)]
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


def terms_needed(item: dict, known: dict[int, int], shown: int, margin: float) -> int | None:
    """The fewest terms at which the recurrence scorer finds the formula, strong; None if never."""
    long = carried_on(item, known, MOST_TERMS)
    series = {**known, **long}
    first, last = min(series), max(series)
    for count in range(shown + 2, last - first + 1, 2):
        sub = {n: series[n] for n in range(first, first + count)}
        found = scan(sub, None, ahead=6, margin=margin)
        for group in found.strong(max(sub)):
            if any(says(h, long, max(sub), max(sub)) for h in group.hits):
                return count
    return None


def why_not(item: dict, known: dict[int, int], train: dict[int, int], result: str) -> tuple[str, int | None]:
    """A reason for anything short of found, and the number of terms that would have been enough."""
    if most_saved(train) < BARS["margin"] + SHORTEST_PATTERN:
        return LITTLE, None
    if result == "ranked":
        return RANKED, None
    need = terms_needed(item, known, len(train), BARS["margin"])
    if result == "weak":
        return WEAK, need
    return (MORE, need) if need is not None else (NONE, None)


def run(
    key: dict,
    bank: Bank,
    report: Callable[[str], None] | None = None,
    copies_wanted: int | None = None,
    clock: Clock | None = None,
) -> dict:
    """The whole test, as plain data. `copies_wanted` scrambled copies, the bars' number unless given."""
    say = report or (lambda _: None)
    clock = clock or Clock()
    bank.clock = clock
    included = [item for item in key["items"] if len(item["terms"]) >= FEWEST_TERMS]
    counted = [item for item in included if eligible(item)]
    depths = list(range(3, bank.depth + 1))
    rows, tally, reasons = [], Counter(), Counter()
    by_depth: Counter = Counter()
    count: Counter = Counter()
    for i, item in enumerate(counted):
        known, train = split(item)
        last_shown, last_known = max(train), max(known)
        truth = carried_on(item, known, AHEAD)
        began = time.perf_counter()
        with clock.stage("phase: scan the key"):
            found = scan(
                train, bank, ahead=len(known) - len(train) + AHEAD, margin=BARS["margin"], clock=clock
            )
        seconds = time.perf_counter() - began
        with clock.stage("phase: judge the key and the smaller grids"):
            result = outcome(found, truth, last_shown, last_known)
            tally[result] += 1
            for depth in depths:
                by_depth[depth] += outcome(found, truth, last_shown, last_known, deepest=depth) == "found"
            for kind in ("bank", "recurrence"):
                count[kind] += outcome(found, truth, last_shown, last_known, kinds=(kind,)) == "found"
            guess = first_guess(found, known, last_shown)
            if guess is not None:
                count["guesses"] += 1
                count["guesses right"] += guess
            strong = found.strong(last_shown)
        with clock.stage("phase: a reason for each miss, with scans on more terms"):
            reason, need = ("", None) if result == "found" else why_not(item, known, train, result)
        if reason:
            reasons[reason] += 1
        top = strong[0].strongest if strong else None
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
                "saved": round(top.bits, 1) if top else 0.0,
                "length": round(top.length(), 1) if top else 0.0,
                "first_guess": guess,
                "seconds": round(seconds, 3),
            }
        )
        if (i + 1) % 25 == 0:
            say(f"key: {i + 1} of {len(counted)} scanned, {tally['found']} found")

    wanted = BARS["copies"] if copies_wanted is None else copies_wanted
    copies_each = math.ceil(wanted / max(len(counted), 1))
    closest = -math.inf
    for i, item in enumerate(counted):
        _, train = split(item)
        for c in range(copies_each):
            mixed = evidence.scramble(train, 1000 + c)
            with clock.stage("phase: scrambled copies"):
                found = scan(mixed, bank, ahead=0, margin=BARS["margin"], clock=clock)
            count["copies"] += 1
            count["alarms"] += bool(found.strong(max(mixed)))
            for hit in found.hits:
                closest = max(closest, hit.net() - found.margin)
        if (i + 1) % 50 == 0:
            say(f"scrambled: {count['copies']} copies, {count['alarms']} with a strong hit")

    of = len(counted)
    kinds = sorted({r["kind"] for r in rows})
    return {
        "key": {
            "source": key.get("source", ""),
            "items": len(key["items"]),
            "included": len(included),
            "counted": of,
        },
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
        "bank_alone": count["bank"],
        "recurrence_alone": count["recurrence"],
        "by_kind": {
            k: {
                "found": sum(r["outcome"] == "found" for r in rows if r["kind"] == k),
                "of": sum(r["kind"] == k for r in rows),
            }
            for k in kinds
        },
        "reasons": dict(reasons),
        "first_guess": {"made": count["guesses"], "right": count["guesses right"]},
        "scrambled": {
            "copies": count["copies"],
            "strong": count["alarms"],
            "closest": None if closest == -math.inf else round(closest, 1),
        },
        "closeness": _closeness(counted, bank, say, clock),
        "timing": _timing(bank, clock, rows),
        "items": rows,
    }


def _timing(bank: Bank, clock: Clock, rows: list[dict]) -> dict:
    """Where the run's time went, and the memory it held. One process, one core: nothing runs in parallel."""
    stages = clock.table()
    each = sorted(r["seconds"] for r in rows)
    slowest = sorted(rows, key=lambda r: -r["seconds"])[:SLOWEST]
    return {
        "bank_seconds_by_size": [round(s, 2) for s in bank.build_seconds],
        "bank_bytes": bank.nbytes(),
        "peak_memory": peak_memory(),
        "phases": {k[len("phase: ") :]: v for k, v in stages.items() if k.startswith("phase: ")},
        "stages": {k: v for k, v in stages.items() if not k.startswith("phase: ")},
        "per_target": {
            "median": round(statistics.median(each), 3) if each else None,
            "p90": round(each[int(0.9 * (len(each) - 1))], 3) if each else None,
            "max": each[-1] if each else None,
            "slowest": [{"a": r["a"], "seconds": r["seconds"], "shown": r["shown"]} for r in slowest],
        },
    }


def _closeness(counted: list[dict], bank: Bank, say: Callable[[str], None], clock: Clock) -> dict:
    with clock.stage("phase: closeness"):
        return _measure_closeness(counted, bank, say)


def _measure_closeness(counted: list[dict], bank: Bank, say: Callable[[str], None]) -> dict:
    """How much of a target's start the nearest bank sequence gets right, beside a scrambled copy's.

    Asked only of targets the bank does not match outright, where "close" could be a signal of
    its own, and of a spread of them, since each costs a pass over the whole bank.
    """
    unmatched = []
    for item in counted:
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


def bars_held(results: dict) -> dict[str, bool]:
    """Each bar set in the plan, and whether it held."""
    guess = results["first_guess"]
    share = 100 * guess["right"] / guess["made"] if guess["made"] else 100.0
    deeper = results["by_depth"]
    return {
        "recall": results["recall"] >= BARS["recall"],
        "scrambled": results["scrambled"]["strong"] <= BARS["scrambled"],
        "first_guess": share >= BARS["first_guess"],
        "deeper_not_fewer": not deeper or results["found"] >= max(deeper.values()),
    }


def verdict(results: dict) -> str:
    """Supported only if every bar holds."""
    return "supported" if all(bars_held(results).values()) else "refuted"
