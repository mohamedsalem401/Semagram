# The Haiku hole fill, read try by try

The counts are in [hole-fill-haiku.md](hole-fill-haiku.md). The plan, and the questions the
reading asks, are in [hole-replay-plan.md](hole-replay-plan.md) ("The model rung"). Every label
is in [hole-fill-haiku-labels.jsonl](hole-fill-haiku-labels.jsonl).

## How it was read

- **Fresh readers labelled all 305 holes,** 10 batches, one reader each. Each reader saw the
  goal, every try, Lean's answers and the original block. The 2 holes outside the count are
  left out below, so the numbers are over 303 holes and 467 tries.
- **Claude read 40 holes itself before seeing any label.** The 40 were picked by a seeded script:
  all 19 open holes, 15 holes closed after try 1, and 6 closed on try 1.
- **Agreement:** 115 of 119 try labels, 37 of 40 routes, 40 of 40 on "goal understood". The
  main split was on "would more tries close it?". Claude said "unlikely" for holes where the
  model restated its `have` four times; the readers said "likely". The recheck below sided with
  the readers: the inner proofs were right.

## The answer

Haiku can fill the steps of a correct sketch. It closed 284 of 303 holes (93.7%) for $1.84. A
mechanical fix to the answer format closes 15 more, 299 of 303 (98.7%). The 4 left are three
of the four largest holes (59, 78 and 97 tactic lines; the 60-line one closed) and one 7-line
hole lost to Mathlib habits.

Its failures are safe ones for open problems. It never called a true goal false. It invented
a name in 3 tries out of 467, and Lean caught each at once. On the three large holes it
left open, it abstained instead of bluffing. Almost every failure is about the answer's format or the library
it runs in, not the mathematics, and the harness can fix those.

What this run cannot say: every goal here was true. On an open problem some sketch steps will
be false. Haiku never once used the `FALSE:` answer, so we do not know yet whether it can say
"false", or whether it would spend four tries on a false step.

## The three questions

### False claims on true goals: none

0 in 467 tries. The readers called 2 tries a wrong idea. On `Greedy.lean:864` try 1 called the
lemma being proved inside its own proof. On `Oeis.lean:192` try 4 blamed the wrong step. Neither
called the goal false.

The large holes show the behaviour wanted. On `Rule145.lean:427` (97 lines) the model analysed
the cases, found that the rim cases hold the work, checked a small case by hand, and wrote no
block, in all four tries. On `Rule73.lean:79` it closed the hole on try 1. It added that a
failing case would mean the statement is false and should be checked before changing the proof.

### Invented names: rare, and caught

There were 3 tries on 2 holes:

- `A084068.lean:243` used `pair_is_pair` twice. The real lemma is `pair_is_pell`. After the
  second "unknown identifier" the model changed route, through `range_N` and `pell_is_pair`, and
  closed it.
- `Rule245.lean:474` used `winSumConst`, which Lean did not know. Try 2 did without it and
  closed the hole.

A bigger source of "unknown" errors was Mathlib habits on the core-Lean side. 55 tries on 44
holes hit "unknown tactic". The tactics were `by_contra` (34), `nlinarith` (11), `split_ifs`
(6), `interval_cases` (5), `linarith` and `push_neg`. There were also Mathlib lemma names:
`le_refl` (4), `not_lt` (2) and `lt_or_ge`. The prompt said "Only Lean's core library is
available (no Mathlib)", and the model still reached for them. Told "unknown tactic", it
usually dropped the tactic on the next try: `Greedy.lean:1160`, `:466`, `:640` and
`Rule245.lean:302` each closed on try 2. In some holes the tactic came back. `Greedy.lean:1331`
used `by_contra` again on try 2 and `nlinarith` on tries 2 and 3. Lean's message says
"unknown tactic" without naming it, and points at a line, which is off by one (see below).

### Does Lean's feedback help? When the error names the fault

The readers' labels:

| Holes | Feedback helped | Mixed | Did not help |
|---|---|---|---|
| 66 closed after try 1 | 47 | 19 | 0 |
| 19 never closed | 0 | 12 | 7 |

It works when the message points at the fault:

- `Greedy.lean:940`: Lean's type mismatch showed `evenTerm (l + 8 + 1)` where the model had
  written `evenTerm (l + 8)`. Try 3 shifted every index by one and closed it.
- `Rule145.lean:327`: "failed to unfold `far`" in a hypothesis that was already unfolded. The
  next try unfolded the goal only.
- `Greedy.lean:1084`: the polynomial gap was right from try 1. Three tries of feedback ground
  the cubic expansion into a form `omega` accepts.

It fails when the fault is in the frame around the proof, as below.

## The main failure: restating the hole's own `have`

A `have` hole looks like `have hkn : n < k := by ?hole`. The model often answers with the whole
line again, `have hkn : n < k := by`, and its proof under it. The inner proof may be right. But
the hole's goal stays open, with `hkn` now in hand.

- This happened in **106 of the 183 failed tries (58%), on 43 holes.** 28 of those holes closed
  later, once the model dropped the extra line. 15 never did.
- **The recheck closes all 15.** Every restating try was checked again with `exact <name>`
  appended, as the plan set out after 26 holes.
- **The inner proofs were often the original block word for word.** `Greedy.lean:284` wrote
  the original `simp [greedyUpTo]` in all four tries. `Rule145.lean:604`, `:613` and `:615`
  wrote the original `unfold far; omega` again and again. `Rule43.lean:119` wrote the original
  five lines on try 1, then closed on try 2 without the extra line.
- **The model often saw the fault and still made it.** On `Rule145.lean:604` try 2 and
  `CA.lean:291` try 2, the prose says to drop the nested `have`, and the code block keeps it.

Two harness faults make this worse:

1. **Error lines are off by one under a `have`.** A block of several lines goes on the line
   after the hole. But the errors count from the hole's own line. So "line 1 of your block:
   unsolved goals" is the outer `have`. The model reads it as its own first line, which is the
   restated `have`, so it rewrites the inner proof instead of the frame. The "unknown tactic"
   lines are off by one in the same way: on `Oeis.lean:65`, `by_contra` is line 2 and the error
   says line 3. An error above the hole gets a negative line: on `Greedy.lean:864`, "line -1"
   for a termination failure.
2. **Errors are cut at 600 characters.** 34 failed tries had an error cut there. On
   `Oeis.lean:192`, `:196` and `Rule145.lean:412` the cut came before the goal line that shows
   the cause. The model said it could not see the full error.

## Other format failures

- **Whole-theorem answers.** 7 tries wrote out the whole theorem. With a `sorry` for the other
  steps they were refused (`Greedy.lean:89`, `:1465`). Without one they redeclared it
  (`Rule73.lean:104` try 2, `Rule145.lean:278` try 4).
- **A proof with an unused name.** On `Greedy.lean:100` try 3, the model proved the goal as
  `have key` with no error and only lacked `exact key`. On try 4 it went back to `by_contra`.

## Not only lookup

The readers put 41 of the 284 closures on a route other than the original's, 22 of them on try
1. Some show real reasoning:

- `Rule145.lean:404`: the original copies the previous case in seven lines. The model reflected
  the previous case with the symmetry lemma `symx`, in three lines.
- `Rule43.lean:195`: the model saw that the step needs `t + p` to be even and proved why, from
  the parity of the cell.
- `Greedy.lean:466`: instead of `interval_cases`, a monotonicity bracket: `fib 7 = 13 < 17 < 21 =
  fib 8`.

Many easy closures copied a sibling bullet (`Rule145.lean:303`, `:307`) or looked up a lemma
(`Greedy.lean:1242`). That is what a filled sketch should look like too.

## What to change before the next rung

1. Accept a restated `have`: strip the line, or append `exact <name>`. Here that is worth 15
   holes.
2. Count error lines from where the block starts, and name the hole's own line as such.
3. When cutting an error, keep the goal at its end, not only the first 600 characters.
4. On the core side, name the usual substitutes in the prompt: `by_cases` or
   `Classical.byContradiction` for `by_contra`; an `omega` disjunction and `rcases` for
   `interval_cases`; `Nat.le_refl` for `le_refl`; no `nlinarith`.
5. Answer a whole-theorem block with its own message: "give only the tactics for the hole".
6. Before open problems: a probe with holes made false on purpose, to see whether Haiku says
   `FALSE:`, abstains, or spends its tries. This run cannot tell.
