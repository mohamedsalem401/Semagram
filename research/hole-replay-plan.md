# The hole replay: what automation alone closes in the library (the plan, set before the run)

*Written and committed on 5 Dec 2026 before the replay ran. The commit that adds this page is the
pre-registration: the list of tactics, what counts and the bars below are fixed by it. The
maintainer asked for the run in conversation on 5 Dec 2026, after choosing this test.*

## Why

Proof search over Lean code needs something to steer it, or it never ends: with about 50 sensible
tactics a step and 10 steps, there are 50^10 files to try. The shape chosen for the loop puts the
search under an argument. A sketch's steps become a Lean skeleton, one `have` per step. Each step
left unproved is a hole, and each hole goes up a funnel: automation first (free), then Haiku, then
Sonnet, then Opus, and back to the sketchers if it still resists. Alternatives were a step-by-step
tactic search with a model choosing each move, and evolving whole files. Both were set aside for now.

[lean-timing.md](lean-timing.md) found that when the idea was right, Lean was not the hard part.
This replay asks how much of the Lean the loop already wrote was in reach of the free rung alone,
so the funnel's first rung is sized from data before it is built.

## What is measured

Code: [semagram/holes.py](../semagram/holes.py) at this page's commit.

- **A hole** is a step whose goal is written where it stands: a `have name : T := by <block>` (a
  `have` without a type, or proved by a term, is not one), or a bullet `· <block>`, in every file of
  `lean/Semagram/` and `lean-mathlib/SemagramMathlib/`. Nested holes count separately.
- **One hole at a time**, its block is replaced by one tactic, the rest of the file left as it was,
  and Lean is asked whether the file compiles with no error and no `sorry`.
- **The list, in order:** `decide`, `omega`, `simp`, `simp_all`, `grind`, `exact?`; on the Mathlib
  side also `norm_num`, `positivity`, `nlinarith`, `aesop` (with their imports added to the file).
  The first that closes the hole is recorded and the rest are not tried. `ring`, `linarith`,
  induction and `try?` are left out on purpose: the rung is meant to be the bare list.
- **Bounds:** heartbeats at the loop's default (400,000); wall time per check twice the whole
  file's own check time plus 10 seconds. A timeout counts as not closed and is reported.
- **A trivial hole** is one whose block is already one bare tactic of the list (`by omega`). It
  would close by construction, so it is reported and not counted.
- **The control:** to save time, each check reads the file only up to the end of the hole's own
  declaration. That cut file with the original block must pass; if it does not, the hole is checked
  in the whole file; if that fails too, the hole is reported and not counted.

Counted before these bars were written (the cut only, no Lean answer): 508 holes, 83 trivial,
425 to try.

## The bars

On the share of counted holes the list closes:

- **50% or more:** build the hole funnel with automation as its first rung.
- **20% to 50%:** build the hole funnel; the cheap-model rung carries it, so measure that next
  (Haiku, 4 tries per hole on what the list left, bar: half of them).
- **Under 20%:** tactic-level search of any kind is not where the cost is; put the effort into
  sketches (H25) rather than search.

Reported beside the bar, with no bar of its own:

- the holes left open, by the number of tactic lines their original block had. A median of 3 or
  fewer points towards a step-by-step search, which closes short specific steps;
- the share closed among holes of two or more tactic lines, since a sketch's steps are bigger
  than most holes here;
- which tactic closed each hole first.

## What it cannot say

- The holes are cut where the provers chose to split their proofs, which favours small steps. The
  share is an upper bound for what the free rung would close on a sketch's steps.
- The library holds only proofs that passed. Steps of arguments that failed are not in it.
- A hole is not weighted by what it cost to write. The replay says what share of steps the free
  rung reaches, not what share of the spend.

## Running it

```bash
python -m semagram holes list
python -m semagram holes replay --workers 8   # writes research/hole-replay.json and .md
```

It spends no Claude calls, only Lean time.

## One change, made before any result was read

*Added on 5 Dec 2026, after the first attempt was stopped and before any hole's outcome was read.*

The first attempt ran 8 checks at once. The cap above, twice the whole file's own check time plus
10 seconds, had been measured with nothing else running, and Lean spreads one file over several
cores. Under 8-way load the controls themselves, the original proofs, ran past that cap: the cache
stopped taking answers after 141 of the 425 controls, and the first control that never answered
passes in 5.9 seconds alone, against a cap of 35. The cap was measuring the load, not the tactics.

So each try's cap is now twice its own hole's control time, measured in the same run under the
same load, plus 10 seconds; the control gets ten times the whole file's time plus a minute. The
run uses 4 checks at once. The list, what counts and the bars are unchanged. Answers Lean gave in
the first attempt are reused from the cache: they are bounded by heartbeats, so they do not
depend on the load. Timeouts are never cached, so every try that timed out runs again.

## The result

*Run on 5 Dec 2026; the counts are in [hole-replay.md](hole-replay.md).*

- **The bar: 120 of 425 counted holes closed, 28.2%,** in the middle band. Build the hole funnel,
  and measure the cheap-model rung next, since it carries the funnel.
- **Automation closes one-liners.** 95 of the 120 closed holes were one tactic line. Of the holes
  with two or more lines, 25 of 221 closed (11%); of those with four or more, 1 of 122. A sketch's
  steps are bigger than most holes, so on them the free rung will sit near or under the 20% bar.
  It is still worth running first, because it costs nothing, but it will not carry a step.
- **The residue is short.** The 305 holes left open had a median of 2 tactic lines, and 184 of
  them had 3 or fewer. That points towards a step-by-step search, as the plan said it would read.
- **`grind` closed the most** (42 first), then `omega` 24, `simp_all` 23, `exact?` 21, `decide` 9.
  Bare `simp` closed 1. On the Mathlib side, `norm_num`, `positivity`, `nlinarith` and `aesop`
  closed nothing that the core list had not closed first.
- **Timeouts:** 53 tries, 51 of them `exact?`; none of those holes closed by another tactic.
- **No control failed.** 423 of the 425 holes were checked in the file cut after their own
  declaration; 2 needed the whole file.
- The first attempt and its fix are in "One change" above. A second run stopped when the machine ran
  out of memory, with 300 holes saved; it resumed from its progress file, and the saved holes were
  not tried again.
