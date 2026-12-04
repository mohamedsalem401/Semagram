"""Write a blind test's results (`trial.run`) as research/<name>.md and .json.

G1's own run writes research/grid-g1.*; G1's scoring run on G0's key writes research/grid-g1-on-g0.*,
which is practice and says so. research/grid-g0.* is G0's record, from the scoring before G1.

The page leads with a `**Result:**` line, which `progress.py` lifts into the progress report.
Every sentence that states a comparison is chosen from the numbers, so a rerun on another key or
a deeper bank cannot leave a claim standing that the table beside it contradicts.
"""

from __future__ import annotations

import json
import statistics

from .. import oeis, paths
from .key import FEWEST_TERMS
from .trial import BARS, CLOSENESS_WINDOW, bars_held, verdict

LABELS = {
    "found": "found: among the five strongest groups",
    "ranked": "ranked: strong, but below the first five",
    "weak": "weak: the right pattern, saving too little beyond its length",
    "missed": "missed: the right pattern never came up",
}
EXAMPLES = 5
PLAN = "research/grid-g1-plan.md"


def _practice(name: str) -> bool:
    return name != "grid-g1"


def _first_share(r: dict) -> float:
    guess = r["first_guess"]
    return 100 * guess["right"] / guess["made"] if guess["made"] else 100.0


def _result(r: dict, name: str) -> list[str]:
    counted, s = r["key"]["counted"], r["scrambled"]
    guess = r["first_guess"]
    line = (
        "**Result:** shown two thirds of the terms, the grid put the entry's own formula among its five "
        f"strongest groups for {r['found']} of {counted} formulas ({r['recall']}%; the bar was "
        f"{BARS['recall']:.0f}%), and {s['strong']} of {s['copies']:,} scrambled copies raised a strong "
        f"hit (the bar was {BARS['scrambled']}). When its strongest group described the whole sequence "
        f"({guess['made']} targets), it foretold every held-out term for {guess['right']} "
        f"({_first_share(r):.0f}%; the bar was {BARS['first_guess']:.0f}%)."
    )
    held = "every bar held" if verdict(r) == "supported" else "not every bar held"
    if _practice(name):
        line += f" This is practice on G0's key and decides nothing; on G1's bars, {held}."
    else:
        line += f" H24 is {verdict(r)}: {held}."
    return [line]


def _bars(r: dict) -> list[str]:
    counted, s, bank, guess = r["key"]["counted"], r["scrambled"], r["bank"], r["first_guess"]
    held = bars_held(r)
    deepest = max(r["by_depth"].values()) if r["by_depth"] else r["found"]

    def mark(key: str) -> str:
        return "yes" if held[key] else "**no**"

    return [
        "## The bars",
        "",
        f"Set in [{PLAN}](grid-g1-plan.md) before G1 ran.",
        "",
        "| Bar | Set | Measured | Held |",
        "|---|---|---|---|",
        "| The formula among the five strongest groups, share of the counted items "
        f"| at least {BARS['recall']:.0f}% | {r['recall']}% ({r['found']} of {counted}) | {mark('recall')} |",
        "| Strong hits on scrambled copies "
        f"| at most {BARS['scrambled']} in {BARS['copies']:,} | {s['strong']} in {s['copies']:,} "
        f"| {mark('scrambled')} |",
        "| The strongest group, when it describes the whole sequence, right on the held-out terms "
        f"| at least {BARS['first_guess']:.0f}% | {_first_share(r):.0f}% ({guess['right']} of "
        f"{guess['made']}) | {mark('first_guess')} |",
        "| The full bank finds no fewer than any smaller bank "
        f"| {bank['depth']} nodes at least as many | {r['found']} against at most {deepest} "
        f"| {mark('deeper_not_fewer')} |",
        "",
        f"A hit is strong when it saves at least {BARS['margin']:.0f} bits beyond its own length. The "
        f"key has {r['key']['items']} items; {r['key']['items'] - r['key']['included']} with fewer than "
        f"{FEWEST_TERMS} known terms and {r['key']['included'] - counted} whose formula holds on fewer "
        f"than {FEWEST_TERMS} of the shown terms are not counted, as the plan said. The bank holds "
        f"{bank['rows']:,} distinct sequences of up to {bank['depth']} nodes over: "
        f"{' '.join(f'`{n}`' for n in bank['nodes'])}.",
    ]


def _parts(r: dict) -> list[str]:
    bank = r["bank"]
    depths = list(r["by_depth"].items())
    out = [
        "## What each part found",
        "",
        "Each row is a grid of its own. A hit's bar is its own length, so a smaller grid changes "
        "only which hits there are.",
        "",
        "| Grid | Found |",
        "|---|---|",
        f"| The recurrence scorer alone | {r['recurrence_alone']} |",
        f"| The bank alone, {bank['depth']} nodes | {r['bank_alone']} |",
        *[f"| Both, with a bank of at most {depth} nodes | {count} |" for depth, count in depths],
        "",
        "| Kind of formula | Found | Of |",
        "|---|---|---|",
        *[f"| {kind} | {v['found']} | {v['of']} |" for kind, v in r["by_kind"].items()],
    ]
    wrong = [row for row in r["items"] if row.get("first_guess") is False]
    if wrong:
        out += [
            "",
            "Where the strongest group was wrong: a pattern that held on the shown terms and then broke.",
            "",
            *[f"- [{row['a']}](https://oeis.org/{row['a']}): `{row['strongest']}`" for row in wrong],
        ]
    return out


def _short(text: str, width: int = 70) -> str:
    return text if len(text) <= width else text[: width - 3] + "..."


def _rest(r: dict) -> list[str]:
    reasons = sorted(r["reasons"].items(), key=lambda kv: -kv[1])
    out = [
        "## What happened to the rest",
        "",
        "| Outcome | Formulas |",
        "|---|---|",
        *[f"| {LABELS[k]} | {r['outcomes'].get(k, 0)} |" for k in LABELS],
        "",
        "| Why not found | Formulas |",
        "|---|---|",
        *[f"| {reason} | {n} |" for reason, n in reasons],
    ]
    needs = sorted(row["terms_needed"] - row["shown"] for row in r["items"] if row["terms_needed"])
    if needs:
        out += [
            "",
            f"For {len(needs)} of them the recurrence scorer finds the formula, strong, once it is shown "
            f"more terms: a median of {statistics.median(needs):.0f} more (from {needs[0]} to "
            f"{needs[-1]}).",
        ]
    if reasons:
        out += ["", "### Examples", ""]
    for reason, _ in reasons:
        out += [f"**{reason[0].upper()}{reason[1:]}**", ""]
        for row in [x for x in r["items"] if x["reason"] == reason][:EXAMPLES]:
            extra = f"; enough at {row['terms_needed']} terms" if row["terms_needed"] else ""
            out.append(
                f"- [{row['a']}](https://oeis.org/{row['a']}): `a(n) = {_short(row['formula'])}` "
                f"({row['shown']} of {row['terms']} terms shown{extra})"
            )
        out.append("")
    return out[:-1] if reasons else out


def _scrambled(r: dict) -> list[str]:
    s = r["scrambled"]
    if s["closest"] is None:
        near = "None had a hit of any kind."
    else:
        side = "under" if s["closest"] < 0 else "over"
        near = f"The nearest any hit came to its bar was {abs(s['closest']):.0f} bits {side} it."
    return [
        "## Scrambled copies",
        "",
        f"{s['copies']:,} copies, each a target's shown terms with their places shuffled, went through "
        f"the same scan. {s['strong']} had a strong hit. {near}",
    ]


def _closeness(r: dict) -> list[str]:
    c = r["closeness"]
    if not c.get("targets"):
        return []
    return [
        "## Is coming close a signal?",
        "",
        "Measured beside the verdict, and deciding nothing (H19). "
        f"For {c['targets']} targets that no bank sequence matches outright, the nearest bank sequence "
        f"got {100 * c['real_median']:.0f}% of the first {CLOSENESS_WINDOW} terms right at the median; "
        f"for a scrambled copy of the same terms it was {100 * c['scrambled_median']:.0f}%. The real "
        f"target was the closer one {c['real_closer']} times and the scrambled copy "
        f"{c['scrambled_closer']} times.",
    ]


def _duration(seconds: float) -> str:
    if seconds < 60:
        return f"{seconds:.1f} s"
    if seconds < 3600:
        return f"{seconds / 60:.1f} min"
    return f"{seconds / 3600:.2f} h"


def _gib(count: int | None) -> str:
    if count is None:
        return "not measured"
    return f"{count / 2**30:.1f} GiB" if count >= 2**30 else f"{count / 2**20:.0f} MiB"


def _timing(r: dict) -> list[str]:
    t = r.get("timing")
    if not t:
        return []
    built, phases = t["bank_seconds_by_size"], t["phases"]
    rest = sum(v["seconds"] for v in phases.values())
    total = sum(built) + rest
    each = t["per_target"]
    memory = t["bank_bytes"]
    out = [
        "## How long it took",
        "",
        f"One process on one core. The run took {_duration(total)}: {_duration(sum(built))} to build the "
        f"bank and {_duration(rest)} for everything after. The bank's rows hold {_gib(memory['rows'])} "
        f"and its look-up tables {_gib(memory['tables'])} at the end; the most the process held was "
        f"{_gib(t['peak_memory'])}.",
        "",
        "| Phase | Time | Share |",
        "|---|---|---|",
        f"| build the bank | {_duration(sum(built))} | {100 * sum(built) / max(total, 1e-9):.0f}% |",
        *[
            f"| {name} | {_duration(v['seconds'])} | {100 * v['seconds'] / max(total, 1e-9):.0f}% |"
            for name, v in phases.items()
        ],
        "",
        "| Nodes | New sequences | Build time |",
        "|---|---|---|",
        *[
            f"| {size} | {rows:,} | {_duration(seconds)} |"
            for size, (rows, seconds) in enumerate(zip(r["bank"]["sizes"], built, strict=False), start=1)
        ],
        "",
        "Inside the scans of the key and of the scrambled copies (the scans on more terms, for the "
        "reasons, are counted only in their phase):",
        "",
        "| Stage | Time | Calls |",
        "|---|---|---|",
        *[f"| {name} | {_duration(v['seconds'])} | {v['calls']:,} |" for name, v in t["stages"].items()],
    ]
    if each["median"] is not None:
        out += [
            "",
            f"One target's scan took {_duration(each['median'])} at the median, {_duration(each['p90'])} "
            f"at the 90th percentile and {_duration(each['max'])} at most. The slowest: "
            + ", ".join(
                f"[{s['a']}](https://oeis.org/{s['a']}) ({_duration(s['seconds'])}, {s['shown']} terms)"
                for s in each["slowest"]
            )
            + ".",
        ]
    return out


def markdown(r: dict, name: str = "grid-g1") -> str:
    key_file = "research/grid-key-g1.json" if not _practice(name) else "research/grid-key.json"
    flag = "" if not _practice(name) else " --key g0"
    if _practice(name):
        title = "# The search grid's G1 scoring on G0's key (practice)"
        note = (
            " This is practice: G1's scoring was designed after reading G0's misses, so its result here "
            "is not evidence. G1 is judged on its own key (research/grid-g1.md); G0's record, from the "
            "earlier scoring, is research/grid-g0.md."
        )
    else:
        title = "# The search grid's blind test (G1)"
        note = " G0's record, from the earlier scoring, is research/grid-g0.md."
    head = [
        title,
        "",
        f"*Generated by `python -m semagram grid trial{flag}` from {key_file} ({r['key']['source']}; "
        f"{oeis.LICENSE}). The scoring and the bars were set in {PLAN} before G1 ran.{note}*",
    ]
    sections = [
        head,
        _result(r, name),
        _bars(r),
        _parts(r),
        _rest(r),
        _scrambled(r),
        _closeness(r),
        _timing(r),
    ]
    return "\n\n".join("\n".join(section) for section in sections if section) + "\n"


def write(results: dict, name: str = "grid-g1") -> None:
    out = paths.root() / "research"
    paths.write_atomic(out / f"{name}.md", markdown(results, name))
    paths.write_atomic(out / f"{name}.json", json.dumps(results, ensure_ascii=False, indent=1) + "\n")
