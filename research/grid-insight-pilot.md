# What the grid says about problems already proved (a pilot)

*Run on 5 Dec 2026 with a bank of up to 7 nodes, on all the known terms of the 11 OEIS entries the
loop has proved. It looks back at proofs that exist, so it decides nothing; the reading in the last
column is Claude's, made with the proof in hand. It asks one question: does the digest name the
fact each proof turns on, the `insight:` line of its semagram?*

The aim, as the maintainer put it on 5 Dec: the grid is for insight for proofs on open problems,
and finding the formulas the OEIS states is only its sanity check ([grid-g1.md](grid-g1.md)).

## Scanning the target

| Entry | What the proof turns on | The digest's strongest line | Reading |
|---|---|---|---|
| [A084068](../semagrams/a084068.sgm) | the pairs come from Pell's equation; a(n) is a Pell number or its companion | `t(n) = 6 t(n-2) - t(n-4)`, and the parity alternates | partly: 6 and -1 are the mark of Pell's equation, for a reader who knows it |
| [A173644](../semagrams/a173644.sgm) | the least d with n^2 + 7m = (n + d)^2 depends only on n mod 7 | `t(n) = 2 t(n-7) - t(n-14)` | restates the conjecture; a parity line built from n mod 7 hints at the classes |
| [A245621](../semagrams/a245621.sgm) | each step is forced unless an even-place term is a cube | the conjecture's recurrence, and `t(2n+1) = n^3` | restates the conjecture |
| [A248982](../semagrams/a248982.sgm) | forced unless a lifting term is a Fibonacci number | the conjecture's recurrence | restates the conjecture |
| [A249264](../semagrams/a249264.sgm) | the pattern breaks at a Pell collision, first at a(986) | a recurrence holding on the 60 known terms | does not see it: the break is past the known terms |
| [A249265](../semagrams/a249265.sgm) | forced unless an even-place term is a Fibonacci number | the conjecture's recurrence | restates the conjecture |
| [A269815](../semagrams/a269815.sgm) | a checkerboard square that reproduces itself | `t(n) = 6 t(n-1) - 8 t(n-2) + 3` | restates the count; the picture is not in the numbers |
| [A270088](../semagrams/a270088.sgm) | the plane blinks once the seed dies out | the same recurrence | restates the count |
| [A270287](../semagrams/a270287.sgm) | four dots that each grow a copy of the early pattern | the same recurrence | restates the count |
| [A271005](../semagrams/a271005.sgm) | a plus of holes that grows by one each two steps | `t(n) = 6 t(n-1) - 8 t(n-2)` | restates the count |
| [A271061](../semagrams/a271061.sgm) | one hole, and a picture that comes back every two steps | the same recurrence | restates the count |

Named outright: 0 of 11. Partly: 2. For the rest the digest restates the conjecture, which checks
it on more terms but adds nothing the problem did not say.

## Scanning a quantity from inside the argument

The facts these proofs turn on are about quantities inside the argument, not about the target's
terms. Two were computed by hand and scanned:

- **A173644, the least d for each n** (5, 3, 1, 6, 4, 2, 7, 5, 3, ...): the digest's strongest line
  is `t(n) = 28 - t(n-1) - ... - t(n-6)`, which says d repeats with period 7. That is the fact
  the proof turns on, though in a clumsier form than `t(n) = t(n-7)`.
- **A249264, the n where n(5n - 3)/2 is triangular**: 1, 5, 221, 1513, 71065, 487085 below
  3,000,000, too few for a scan. They are the Pell collisions the proof names.

So in this pilot the grid gave insight only when it was handed the right quantity, and choosing
that quantity was the step that needed understanding of the problem.
