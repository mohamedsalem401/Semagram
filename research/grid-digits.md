# Digit automata: the results

*Run on 5 Dec 2026, on the plan committed before anything ran:
[grid-digits-plan.md](grid-digits-plan.md). Finder D is [grid-digits.py](grid-digits.py), and its
automata are in [grid-digits.json](grid-digits.json). Writer G3 is
[grid-proofs-lean3.py](grid-proofs-lean3.py), and Lean's verdicts are in
[grid-digits-lean.json](grid-digits-lean.json). This follows "Beyond tables" in
[grid-proofs.md](grid-proofs.md).*

## In short

| Test | Result | The plan's verdict |
|---|---|---|
| D on the 150 rules | 143 pass every cell to stage 511 | at least 140: the kernel count is a reliable sign |
| Negative controls, Rules 137 and 782 | no automaton | T4's claim stands |
| Positive controls, Rules 43, 73 and 245 | all three pass | D works |
| G3 on Rules 145 and 153 (A270287) | Lean accepts both | G3 works |
| G3 on the 143 automata | 143 of 143 accepted | at least three quarters: G3 scales as G2 did |

A digit automaton states a picture that no table can. A270287's self-similar picture is one. D
finds such an automaton for 143 of the 150 rules that look automatic but have no table law. Each
one gives every cell of every stage to 511, though D saw only stages below 128. G3 then writes a
core-Lean proof that the automaton is the picture at every stage, with no hand edit. Lean accepts
all 143. Together with the 550 table laws G2 proved, 693 of the 1,024 rules now have a picture
proved in Lean: G2's from each law's first stage on, G3's at every stage.

None of this reaches the open conjectures. Rules 137 and 782 get no automaton, and every conjecture
on the 150 rules was already settled elsewhere.

## The finder, D

An automaton reads the binary digits of t, x and y together, lowest first. Its states are the
pictures of the 2-kernel: after k digit triples with low parts a, b and c, the state is the picture
(t, x, y) ↦ cell(2^k t + a, 2^k x + b, 2^k y + c). D works on the cell's own value in the quadrant
x, y ≥ 0. It fits on t, x, y < 128 only, and then checks every cell of stages 0 to 511 with
x, y ≤ 511.

- **143 of 150 pass**, with no wrong cell. Their automata have 5 to 23 states, and every state is
  met within 4 digits. The bar was 140.
- **The automata have more states than the kernel counts** of
  [grid-proofs-kernel.json](grid-proofs-kernel.json), up to three times as many. D counts the
  states of every level together, where the kernel file counted one level at a time. And D works
  on the cell's own value, whose background can flip with t, not on its difference from the
  background. Rules 145 and 153 have 23 states where the difference had 9 at one level.
- **The 7 that fail** are Rules 129, 131, 385, 465, 558, 686 and 942. They have the largest kernels
  of the 150, with 17 to 22 pictures at the last level, where every rule that passes has at most
  12. In each, some picture matched two different states on its small window. D records such a
  double match, and it marked the failures exactly: the 7 rules with one are the 7 that fail. Each
  fits stages below 128 perfectly, and first goes wrong at stage 182 or 195.
- **Controls.** Rules 137 and 782 still have new pictures at depth 5 (2,765 and 3,502 states by
  then), so they get no automaton. Rules 43, 73 and 245, whose table laws G2 proved, all pass.

**A refit, not in the plan.** The 7 failures were fitted again on t, x, y < 256, with the same check
to stage 511. Four pass: Rules 465, 558, 686 and 942, with 18 to 37 states. Rules 129, 131 and 385
still have a double match, and fail at stage 390. This refit does not count towards the bar. For
four rules, the miss came from the size of the fit window. For Rules 129, 131 and 385 it is open
whether a larger window would do. Their kernel counts had stopped growing, at 17 and 22.

## The writer, G3

G3 writes a core-Lean file from the rule number and the automaton. The file defines the automaton
`A` by recursion on the digits, with its transition table written as one number. It proves

> `picture (t : Nat) : ∀ x y : Int, cell t x y = A 0 t x.natAbs y.natAbs`,

where `cell` is the rule run from one ON cell, defined as in G2's files.

- **The step needs the automaton to obey the rule.** A at stage t + 1 must be the rule applied to
  A at the cell and its four neighbours. At |x| = 0 both neighbours in x sit at |x| = 1.
- **A second induction, on the digits, proves that.** A *product state* holds six tracks: the cell
  one stage later, the cell, and its four neighbours. Each track is an automaton state and the
  carry of its offset (t + 1, n + 1, n − 1, ...). Reading one more digit triple moves every track.
- **What is proved once, and what is checked.** The arithmetic of a carry is proved once, by
  `omega`, in a form that does not depend on the rule. Python lists the reachable product states.
  Lean checks two things by `decide +kernel`: the list is closed under reading a digit triple, and
  the rule holds on every state once the digits run out. Stage 0 is proved the same way, with one
  track.
- **Unlike G2.** G2 splits the step on a cell's situation, a few clamped numbers, and closes each
  case with `omega` or `decide`. G3's cases are the product states, and Lean's kernel runs through
  all of them in one `decide`. Rule 145 has 710 product states, and its file is about 41 KB.

**Rules 145 and 153.** Lean accepts both: 23 automaton states, 710 product states, 4 states at
stage 0, in 61 and 71 seconds. The two rules differ only when an ON cell has exactly one ON
neighbour. Their automata are the same, so that case never arises in the picture.

**All 143.** Lean accepts all 143, each proof on the standard axioms only. The automata have 5 to 23
states, and 90 to 914 product states, with a median of 185. A check took 8 to 139 seconds,
with a median of 21. The slowest were Rules 614 and 582, at 139 and 121 seconds.

## The family on these rules

The OEIS copy at 121d610dbf holds 3,291 entries about these automata. 254 are about the 150 rules,
and 120 of those state a conjecture, 151 conjectures in all. Every one of the 120 is settled:

- lefttosolve.com proved 101 and disproved 17;
- A. R. Cohen's preprint ([settled-elsewhere.json](settled-elsewhere.json)) proved 16. Two of them
  have no lefttosolve proof: A270126 (Rule 86) and A270287 (Rule 145). On A270222
  (Rule 131) the two sources disagree: lefttosolve marks it disproved, the preprint proved. The
  entry has two conjectures, and this run did not look into which is which. D has no automaton for
  Rule 131.

So nothing here is new. A file of G3 proves a rule's picture, not an entry's formula. To prove a
count, such as A270287's, from the picture needs a further step, as the preprint's tables and the
loop's own proof by copies ([a270287.sgm](../semagrams/a270287.sgm)) each do. That step was out of
scope. Cohen's preprint proved A270287 first, with a certified digit automaton, and the loop's
proof by copies came second. G3's file is a third proof of the picture, not of the count.

## Deviations from the plan

1. **The Lean runner.** The plan said each file is checked by `semagram.lean.check`. G3 runs the same
   command (`lake env lean --json`) itself, so that it can watch memory: a watcher stops a check
   whose Lean process passes 8 GB. Each file ends with `#print axioms` of its theorem, and a file
   counts only if the proof uses the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
   The watcher never stopped a check.
2. **The refit** above was added after the run. It is reported apart and counts towards nothing.
3. **Load.** Other sessions ran Lean checks on the same machine, so the times above are under load.

## What this settles, and what it does not

- **Digit automata reach past tables.** Of the 150 rules that look automatic but have no table law,
  D describes 143 by an automaton, and Lean proves all 143 pictures with no hand edit.
- **A270287's picture** is proved a third way, after Cohen's automaton and the loop's copies.
  Its count is not derived here.
- **The open conjectures stay where they were.** Rules 137 and 782 get no automaton, as the
  kernel counts said. Tables and digit automata both stop short of them.
