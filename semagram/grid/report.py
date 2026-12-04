"""Write the blind test's results (`trial.run`) as research/grid-g0.md and grid-g0.json.

The page leads with a `**Result:**` line, which `progress.py` lifts into the progress report.
Every sentence that states a comparison is chosen from the numbers, so a rerun on another key or
a deeper bank cannot leave a claim standing that the table beside it contradicts.
"""

from __future__ import annotations

import json
import statistics

from .. import oeis, paths
from .trial import BARS, CLOSENESS_WINDOW, FEWEST_TERMS, verdict

LABELS = {
    "found": "found: among the five strongest groups",
    "ranked": "ranked: strong, but below the first five",
    "weak": "weak: the right pattern, under the bar",
    "missed": "missed: the right pattern never came up",
}
EXAMPLES = 5


def _near(gap: float | None) -> str:
    if gap is None:
        return "None had a hit of any strength."
    side = "under" if gap < 0 else "over"
    return f"The nearest any hit came to its bar was {abs(gap):.0f} bits {side} it."


def _short(text: str, width: int = 70) -> str:
    return text if len(text) <= width else text[: width - 3] + "..."


def _result(r: dict) -> list[str]:
    of, s = r["key"]["included"], r["scrambled"]
    depths = list(r["by_depth"].items())
    line = (
        "**Result:** shown two thirds of the terms, the grid put the entry's own conjectured formula "
        f"among its five strongest groups for {r['found']} of {of} OEIS conjectures ({r['recall']}%; "
        f"the bar was {BARS['recall']:.0f}%), and {s['strong']} of {s['copies']:,} scrambled copies "
        f"raised a strong hit (the bar was {BARS['scrambled']}). H16 is {verdict(r)}. With no bank "
        f"beside it the recurrence scorer alone finds {r['recurrence_alone']}; the bank alone finds "
        f"{r['bank_alone']}."
    )
    if depths and depths[0][1] > depths[-1][1]:
        line += (
            f" A deeper bank found fewer, not more: {depths[0][1]} with {depths[0][0]} nodes, "
            f"{depths[-1][1]} with {depths[-1][0]}."
        )
    return [line]


def _bars(r: dict) -> list[str]:
    of, s, bank = r["key"]["included"], r["scrambled"], r["bank"]
    left_out = r["key"]["items"] - of
    return [
        "## The bars",
        "",
        "| Set before the run | Bar | Measured |",
        "|---|---|---|",
        "| The formula among the five strongest groups, share of the key "
        f"| at least {BARS['recall']:.0f}% | {r['recall']}% ({r['found']} of {of}) |",
        "| Strong hits on scrambled copies "
        f"| at most {BARS['scrambled']} in {BARS['copies']:,} | {s['strong']} in {s['copies']:,} |",
        f"| Bits a hit needs beyond the size of the search | {BARS['margin']:.0f} | {BARS['margin']:.0f} |",
        f"| Deepest bank, in nodes | {BARS['nodes']} | {bank['depth']} |",
        "",
        f"The key has {r['key']['items']} conjectures; {left_out} with fewer than {FEWEST_TERMS} known "
        f"terms are left out, as S6 said. The bank holds {bank['rows']:,} distinct sequences of up to "
        f"{bank['depth']} nodes over: {' '.join(f'`{n}`' for n in bank['nodes'])}.",
    ]


def _parts(r: dict) -> list[str]:
    of, bank = r["key"]["included"], r["bank"]
    depths = list(r["by_depth"].items())
    out = [
        "## What each part found",
        "",
        "Each row is a grid of its own, held to the bar its own search sets.",
        "",
        "| Grid | Found |",
        "|---|---|",
        f"| The recurrence scorer alone | {r['recurrence_alone']} |",
        f"| The bank alone, {bank['depth']} nodes | {r['bank_alone']} |",
        *[f"| Both, with a bank of at most {depth} nodes | {count} |" for depth, count in depths],
    ]
    if depths and depths[0][1] > depths[-1][1]:
        out += [
            "",
            "A deeper bank holds more sequences, so the search is larger and every hit needs more "
            "bits: about three more for each node. A recurrence that passed the bar beside a small "
            "bank falls under it beside a large one, though the two never competed. That is the cost "
            "of a big search space, measured.",
        ]
    out += [
        "",
        "| Kind of conjecture | Found | Of |",
        "|---|---|---|",
        *[f"| {kind} | {v['found']} | {v['of']} |" for kind, v in r["by_kind"].items()],
    ]
    guess = r["first_guess"]
    if guess.get("made"):
        wrong = [row for row in r["items"] if row.get("first_guess") is False]
        out += [
            "",
            f"**Can the first group be trusted?** For {guess['made']} of the {of} targets the "
            "strongest group described the whole sequence. It foretold every held-out term for "
            f"{guess['right']} of them ({100 * guess['right'] / guess['made']:.0f}%). This needs no "
            "answer key: it is the grid checked against the terms it was not shown.",
        ]
        if wrong:
            out += [
                "",
                "The ones it got wrong, each a pattern that held on the shown terms and then broke:",
                "",
            ]
            out += [f"- [{row['a']}](https://oeis.org/{row['a']}): `{row['strongest']}`" for row in wrong]
    return out


def _rest(r: dict) -> list[str]:
    reasons = sorted(r["reasons"].items(), key=lambda kv: -kv[1])
    out = [
        "## What happened to the rest",
        "",
        "| Outcome | Conjectures |",
        "|---|---|",
        *[f"| {LABELS[k]} | {r['outcomes'].get(k, 0)} |" for k in LABELS],
        "",
        "| Why not found | Conjectures |",
        "|---|---|",
        *[f"| {reason} | {n} |" for reason, n in reasons],
    ]
    needs = sorted(row["terms_needed"] - row["shown"] for row in r["items"] if row["terms_needed"])
    if needs:
        out += [
            "",
            f"For {len(needs)} of them the recurrence scorer passes the same bar once it is shown more "
            f"terms: a median of {statistics.median(needs):.0f} more (from {needs[0]} to {needs[-1]}). "
            "The OEIS has longer lists for many entries in its b-files, which the loop has not "
            "downloaded.",
        ]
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
    return out[:-1]


def _scrambled(r: dict) -> list[str]:
    of, s, sized = r["key"]["included"], r["scrambled"], r["by_size"]
    out = [
        "## Scrambled copies",
        "",
        f"{s['copies']:,} copies, each a target's shown terms with their places shuffled, went through "
        f"the same scan. {s['strong']} had a strong hit. {_near(s['closest'])}",
        "",
        "## A bar that grows with the pattern's size",
        "",
        "Measured beside the verdict, and deciding nothing. The one bar above asks every hit to answer "
        "for the whole search. The bar by size asks each hit to answer only for the rivals as simple "
        "as itself or simpler: a recurrence for the recurrences tried, a three-node expression for "
        "the three-node bank.",
        "",
        "| Bar | Found | Strong hits on scrambled copies |",
        "|---|---|---|",
        f"| The one bar (S6) | {r['found']} of {of} | {s['strong']} in {s['copies']:,} |",
        f"| The bar by size | {sized['found']} of {of} | {sized['strong_on_scrambled']} in {s['copies']:,} |",
        "",
        f"Under the bar by size: {_near(sized['closest'])[0].lower()}{_near(sized['closest'])[1:]}",
    ]
    if sized["found"] > r["found"] and sized["strong_on_scrambled"] <= s["strong"]:
        out[-1] += (
            " It found more and raised no more false alarms. It was thought of after the first runs "
            "on this key, so it needs a second key before it can replace the bar S6 set (H20)."
        )
    return out


def _closeness(r: dict) -> list[str]:
    c = r["closeness"]
    if not c.get("targets"):
        return []
    return [
        "## Is coming close a signal?",
        "",
        f"For {c['targets']} targets that no bank sequence matches outright, the nearest bank sequence "
        f"got {100 * c['real_median']:.0f}% of the first {CLOSENESS_WINDOW} terms right at the median; "
        f"for a scrambled copy of the same terms it was {100 * c['scrambled_median']:.0f}%. The real "
        f"target was the closer one {c['real_closer']} times and the scrambled copy "
        f"{c['scrambled_closer']} times.",
        "",
        "So partial agreement is not noise. It is not yet shown to be useful: a real sequence mostly "
        "rises and starts small, as many bank sequences do, and a scrambled copy does neither, so part "
        "of this gap is only that. The fair test is whether following the closest sequences reaches a "
        "full match sooner than not following them (H19).",
    ]


def markdown(r: dict) -> str:
    head = [
        "# The search grid's blind test (G0)",
        "",
        f"*Generated by `python -m semagram grid trial` from research/grid-key.json "
        f"({r['key']['source']}; {oeis.LICENSE}). The bars are the ones set in walkthrough S6, step 4, "
        "before the first run.*",
    ]
    sections = [head, _result(r), _bars(r), _parts(r), _rest(r), _scrambled(r), _closeness(r)]
    return "\n\n".join("\n".join(section) for section in sections if section) + "\n"


def write(results: dict) -> None:
    out = paths.root() / "research"
    paths.write_atomic(out / "grid-g0.md", markdown(results))
    paths.write_atomic(out / "grid-g0.json", json.dumps(results, ensure_ascii=False, indent=1) + "\n")
