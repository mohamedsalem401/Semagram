# Filling the grid's gaps, and freezing what it finds: the plan

*Written on 5 Dec 2026, before anything below was built or run. The maintainer asked for it after
[grid-proofs.md](grid-proofs.md): look closely at single proofs, fill the node types the hard steps
need, and freeze what the grid finds, by value rather than by spelling, so that it keeps finding new
paths.*

## Why

[grid-proofs-n.md](grid-proofs-n.md) gave the grid each known step of six proofs in n. It found the
next step 3 times in 25, and with no step given it named none. T6 froze pieces as building blocks to
reuse, which was not the maintainer's idea. They meant the opposite: forbid what has been found, so
the search must go elsewhere, and catch the workarounds that rebuild a forbidden piece another way.

Read closely, the misses are of three kinds:

- **A missing operation.** Q combines two quantities with + − × gcd // %. It has no square root, no
  split by n mod q, no "where does x sit among the cubes", and it drops every constant quantity, so
  an invariant such as H² − 2P² = ±1 is thrown away as soon as it is formed.
- **A missing budget.** A084068's N and its root r stop at n = 12, because the blind program
  searches for them.
- **A lemma about all n**, such as "7j³ + 12j² + 8j + 2 is never a cube". The grid can state such a
  lemma and show where it would have to fail; it cannot prove it.

## The hard steps, one proof at a time

This is the key. A line states a step when it says the step's fact, about the quantities the line
names, with no step of the proof given. Claude marks each line against the key; the maintainer can
mark again.

| Key | Problem | Step | Before |
|---|---|---|---|
| K1 | A084068 | one of N and N + 1 is a square, the other twice a square | not |
| K2 | A084068 | a(n) is the root of N's square part: N = a² or 2a², alternating (the proof's "a is P or H") | not |
| K3 | A084068 | the root r of N(N + 1)/2 is the product of the two roots | found only with P and H given |
| K4 | A084068 | the two roots satisfy a unit relation: 2y² − x² = ±1, or (2N + 1)² − 8r² = 1 | not |
| K5 | A084068 | so the two factors are coprime, and gcd(N, r) is the root a | not |
| K6 | A173644 | each class of n mod 7 is a straight line in n | not |
| K7 | A245621 | the even-place term is a cubic in n (the proof writes it 7n³ − 9n² + 5n − 1) | not |
| K8 | A245621 | the average at each step is a cube, of ⌈n/2⌉ or the like | not |
| K9 | A245621 | no even-place term is a cube on the terms seen; where each one sits among the cubes | not |
| K10 | A248982 | the average is a Fibonacci number with a linear index | not |
| K11 | A248982 | the even-place term is F(m + 2) + 2m F(m + 1), for the right m | not |
| K12 | A248982 | no even-place term is a Fibonacci number; each sits strictly between two | not |
| K13 | A249264 | the odd-place term is n(5n − 3)/2, the even-place term the triangular average | not |
| K14 | A249264 | a heptagonal number is triangular exactly on a Pell equation, first past the start at n = 221 | not |
| K15 | A249265 | the even-place term is F(m + 1) + 2m F(m), for the right m | not |
| K16 | A249265 | no even-place term is a Fibonacci number; each sits strictly between two | not |

K14 needs the 221st term, past the 200 the grid sees, so only a symbolic step could state it. It is
in the key so that missing it is counted.

These six proofs were read before the new node types were chosen. So a pass shows that the gaps
*can* be filled. It does not show that the filling carries over to problems nobody looked at. That is
what pool U2 is for (below), and it is reported, not held to a bar.

## The new node types

Each comes from a row of the key.

1. **Split by n mod q** (K2, K6 to K16). Any quantity Y gives Y(qk + r) as a sequence in k, for
   q = 2 always and for every modulus q ≤ 12 that a line of the grid shows. Everything below also
   runs on each class.
2. **Polynomial in n or k** (K6, K7, K13). A class that is a polynomial of degree at most 4, exact on
   every term, is stated as one.
3. **Square and cube part** (K1, K2, K3). A positive x is written c · r² (or c · r³) with c at most
   30 and free of squares (cubes); the core c and the root r become quantities where they exist.
4. **Place among a family** (K9, K12, K16). For squares, cubes, triangular numbers, Fibonacci
   numbers and powers of 2: whether x is a member, the index of the largest member at most x, and
   the gaps to the members on either side.
5. **Relations** (K3, K4, K10, K11, K15). Integer polynomial relations of degree at most 2 among at
   most three quantities, with the columns 1, n, n² and (−1)^n, and a small catalogue of named
   sequences: n^k, 2^n, 3^n, F(n + s), the Lucas numbers, the Pell numbers and their companions, at
   shifts −2 to 3, and n times each. A relation is found exactly, on as few terms as it has
   unknowns plus ten, and must then hold on every other term. A constant quantity is kept here: it
   is an invariant.
6. **gcd of found quantities, and coprimality** (K5). gcd(X, Y) for any two quantities, not only
   the base ones. When it is 1 on every term, or equal to a quantity, the relations above say why.
7. **Extension** (the budget). A quantity with fewer than 40 terms whose best line describes the
   whole sequence is extended by that line to the full range, and marked *extended*: anything built
   on it is a conjecture about the terms past the ones computed.
8. **Pell transform** (K14), symbolic. If a polynomial term q(n) of degree 2 is tested for
   membership in a family of degree 2 (squares, triangular), completing the square gives a Pell
   equation X² − D Y² = c. Its solutions up to a bound are listed, and the first one past the start
   is stated, even beyond the terms seen.

## Freezing, by value

The aim is to stop the grid from re-finding what it already has, by whatever route.

- **A quantity** is a workaround if its values are a rational combination of frozen quantities
  built from the same base quantities, of their shifts by up to 3 places, and of 1, n, n² and
  (−1)^n. So (s − 1) − (n − 1) is caught when s − n is frozen, and so is a lag of it. The test is a
  rank test on exact values. The base quantities a quantity is built from are its *ingredients*:
  two quantities with the same values but no ingredients in common are not a workaround of each
  other, they are a discovery, and the relation between them is stated. That is how "the root of
  N's square part is a(n)" survives freezing a(n).
- **A relation** is a workaround if it follows from frozen relations by multiplying by 1, n or a
  quantity in them, shifting by up to 3 places, and adding: a linear-algebra test on coefficients.
  A derived quantity's own definition (core · root² = x, for one) is frozen as soon as it is made.
- **What is frozen at the start**: the definition of a(n), the conjecture itself, and the trivial
  columns. Nothing else.
- **The loop.** Each round makes the new quantities, scans them with the grid and finds relations,
  drops the workarounds, and shelves the strongest remaining lines, at most five a round. What is
  shelved is frozen, and the next round builds on the shelved quantities. It stops at 40 shelved
  lines, at 30 minutes, or when no line clears the bar.
- **The bar** is the grid's own: a line must save more bits than it takes to say, by 10. A relation
  saves the bits of the terms it was not fitted on.

Two traps, declared now. Late rounds can shelve noise that only looks good next to what is left;
the absolute bar is the guard, so the loop stops rather than dredges. And a recurrence shared by two
quantities, as P and H share one, must not ban the second when the first is frozen: only values are
frozen, never a recurrence family.

## The tests

**F1. The key, with no step given.** Run the loop on the six problems, from the base quantities
alone. Claude marks the first 40 shelved lines of each against the key.

- **At least 9 of the 16:** the gaps can be filled; the new node types join the grid.
- **5 to 8:** partly; the report says which kinds of step stay missing.
- **At most 4:** the gaps are not filled by node types; they need something else.

**F2. Freezing pays.** The same run with freezing off (workarounds kept, nothing frozen). Count the
key steps in the first 40 lines both ways.

- Freezing pays if it states at least 2 more key steps than the run without it, or the same steps
  in half the lines.

**F3. Workarounds caught.** Of the lines the detector drops, Claude reads 30 at random per problem.
Any that states a key step the shelf does not have is a wrong drop; any shelved line that is a plain
rebuild of an earlier one is a miss.

- The detector holds if there are at most 2 wrong drops in all, and at most 1 miss in 10 shelved lines.

**F4. Controls.** Each problem's base quantities, each shuffled on its own, keep their values but
lose every relation. The loop runs on them.

- At most 1 shelved line per problem may clear the bar. More means the new node types find patterns
  in noise, and F1 does not stand.

**F5. Pool U2**, as [grid-proofs-plan.md](grid-proofs-plan.md) defines it, reported with no bar.
These entries have no blind program, so the base quantities are n and the entry's own terms. The
report gives the first ten shelved lines of each.

## What this does not settle

- The new node types were chosen by reading these six proofs. F1 can show that the gaps can be
  filled, not that the grid will find hard steps in proofs it has not seen.
- A shelved line is a statement on 200 terms or fewer. Turning one into a Lean lemma is a separate
  step: for identities among sequences that satisfy linear recurrences, a bounded number of terms
  is a proof, and that step is not built here.
- Lemmas of the kind "never a cube" stay unproved. The grid states them and shows where they would
  have to fail.
