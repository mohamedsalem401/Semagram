# From the grid to a proof: five tests, set before they run

*Written and committed on 5 Dec 2026, before any of the tests below ran. The maintainer asked for
an automated way from the grid to proofs: first on the proved problems with no step given, then
with one important step given, then along known steps one after another, and then on open
problems. Results go in `grid-proofs.md`.*

## What was seen before this was written

- The exploratory scans of A173644 in conversation. The square root s that the definition names
  gave `s(n) = s(n-7) + 7`. Its difference s − n gave `7 - (2n mod 7)`. And a(n) − a(n−7), with that
  difference supplied as an input, gave twice it. A173644 is therefore left out of T1 and T2.
- Pictures at stage 13 of Rules 65, 115, 123, 137, 337 and 782, and stages 3, 7 and 15 of Rule 86.
- [grid-steps.md](grid-steps.md): tracing named 3 of 11 key facts; building blocks named 0.

## The open pool

The OEIS copy at 121d610dbf holds 3,291 entries about the 5-cell automata whose names say
"5-celled von Neumann neighborhood", and 566 of them state a conjecture.

- lefttosolve.com has settled 548 of the 566: 410 proved and 138 disproved.
- Of the other 18, A. R. Cohen's preprint ([settled-elsewhere.json](settled-elsewhere.json))
  proved seven, and the loop proved some of the same.
- The entries themselves record that three are false: A285842, A285945 and A285946, which fail at
  n = 28.
- That leaves **pool U1**, eight entries open everywhere we can read:
  - A279141 to A279144: Rule 137's x-axis in binary and decimal, from the left edge and from the
    origin;
  - A284024 to A284027: the same four for Rule 782.

  All eight carry Chai Wah Wu's 2024 recurrence conjectures.

**Pool U2** is the 45 conjectures in [oeis-conjectures.json](oeis-conjectures.json) that the terms
test true and that no source settles. It is reported, not held to a bar: it mixes digit questions,
which no method here touches, with counting problems a transfer matrix could settle.

## The tools

**Q, the quantity scan (problems in n).** Q needs no step given.

1. The base quantities are n, a(n), and every integer local of the blind program in
   [grid-steps/](grid-steps/), at its final value for each n.
2. The candidates are the base quantities, plus every result of one operation (+, −, ×, gcd, //,
   mod) on two of them.
3. Each candidate with at least 12 values is scanned by the grid (G1's scoring, a bank of 7 nodes).
4. A candidate is dropped when its strongest line is the conjecture's own recurrence or a(n)'s
   own description.
5. The rest are ranked by the length of their shortest whole-sequence line, then by the bits it
   saves. The output is the top five.

**C, the chain.** Take a quantity X whose line has a lag p (a term t(n − p)) or a modulus m (a
`mod m`).

1. For every other base quantity Y, form Y(n) − Y(n − p) and Y mod m.
2. Scan each of these with X and the base quantities as leaves of the bank.
3. Report the strong lines that use a leaf.
4. Repeat for at most three rounds, each round starting from the quantities the last one named.

**L, the picture law (automata).** L needs no step given.

1. Each cell (x, y) at stage t gets the following features:
   - whether it lies on an axis, and whether on a diagonal;
   - x, y, x + y and x − y, each mod 2 and mod 4;
   - t mod 2 and t mod 4;
   - t − |x| − |y| and t − max(|x|, |y|), each capped at 3 and at −1.
2. A *law* is a table over a set of at most four features. It gives, for every cell with
   |x|, |y| ≤ t + 1 at every stage from t0 to 40, whether the cell differs from the background.
3. The law is kept only if the same table predicts every such cell of stages 41 to 80 exactly.
4. The law with the smallest table wins, its size counted in bits.
5. For an x-axis entry the cells are those on the axis, and the features may also look at the
   cells one and two rows off the axis.

**G, the Lean writer.** Given a law and a conjecture, G writes a `lean-mathlib/` file. The file
proves that the cell equals the law from stage t0 on:

- the base case by checking a finite box, with the cells far out at the background;
- the induction step by splitting into cases closed by `omega` and `decide`;
- then the conjecture itself, from the law.

G writes the whole file. Any edit by hand is logged and counts against "automated". No `sorry`,
`native_decide` or other escape, as everywhere in the library.

## The tests

**T1. No step given.** The ten proved problems other than A173644:

- Q runs on A084068, A245621, A248982, A249264 and A249265;
- L runs on A269815, A270088, A270287, A271005 and A271061.

Each is marked named, partly or not against its semagram's `insight:` line, as in grid-steps. The
rows are shown, and the maintainer can mark them again.

- **At least 6 of 10 named:** the no-step road is the main one. **At most 2:** a step must be
  given.

**T2. One important step given.** For each problem T1 did not name, give the quantity or picture
that the proof's first step introduces, taken from its `insight:` line. Run C (in n) or compare
the stated picture with the pictures (automata). A problem counts if one further step of its proof
comes out.

- **At least half of the T1 failures count:** giving one step is enough to build on.

**T3. Known steps, one after another.** The proof trees `a173644.tree` and `a245621.tree` give the
steps of two proofs, and the `insight:` lines give the steps of the other nine. For each transition
from step k to step k + 1, give the quantities named up to step k and ask whether C produces step
k + 1. Report how many transitions were found, out of how many.

- **At least half:** the chain becomes a role's tool.

**T4. Open problems.** L and G run on pool U1. A conjecture counts only when Lean accepts G's file,
`verify-all` passes, and no hand edit was needed.

- **At least 5 of the 8:** the method takes down most of the open pool. Fewer is reported as it is.
- U2 is reported row by row, with what Q and C said about each.

**T5. Reach, with negative controls.** L runs on all 1,024 rules. Report the share of rules with a
law that passes its held-out stages. For every family entry lefttosolve settled, the terms the law
implies must match the entry's terms. A law must never confirm a conjecture that lefttosolve or the
entry has disproved.

- **Any conflict** stops T4's claims until it is explained.

## Deviations, declared before L ran

1. **Symmetric residues.** The features also include |x| mod 4, |y| mod 4, (|x| + |y|) mod 4 and
   (|x| − |y|) mod 4. Every picture here is symmetric under x → −x, and a residue of the signed x
   cannot state a symmetric law mod 4: the cells at x = 1 and x = −1 are 1 and 3 mod 4.
2. **Half-speed edges.** The features also include t − 2|x| − 2|y| and t − 2 max(|x|, |y|), capped
   at 3 and at −1. The traced radii of grid-steps grew at speed 1/2 for several rules. Caveat: this
   plan's writer had also read A269815's insight, whose square grows at half speed. If its law uses
   one of these two features, the T1 row says so.

## L2, a richer law language, declared before it ran

T5 gave a law to 542 of the 1,024 rules, but only 157 of the family's 3,291 entries are about
those rules, and T4's two rules (137 and 782) have none. So L2 adds more features:

- residues mod 3, 6 and 8 of x, y, |x|, |y|, |x| + |y|, |x| − |y| and t;
- the edge distances t − |x| − |y|, t − max(|x|, |y|) and their half-speed forms, capped at −2
  and at 6;
- min(|x|, |y|) capped at 3, which marks a band along the axes.

Laws of up to five features are searched by a beam that keeps the 40 best partial sets, scored
by how many fitted cells clash. The held-out rule (stages 41 to 80) is unchanged. L2 runs only on
the rules L left without a law, and it reports separately. It never replaces an L row of T1.

## T6, added on the maintainer's suggestion before it ran: frozen paths

The maintainer, mid-run: freeze the nodes or paths that give the already known steps, and keep
freezing as more non-naive paths are found.

**The rule.** When Q, C or L produces a line that T1, T2 or T3 marked as a step of a known proof,
the expression or move that produced it is *frozen*:

- a derived quantity such as `s - n`, or a chain move such as "lag p of Y, with X as a leaf",
  becomes a named node of the bank;
- a picture law's feature set becomes a preferred feature set, tried first.

Frozen pieces are never refitted on the problem they came from.

**The test.** Leave one proved problem out at a time. Freeze only what the other ten gave, then
run the tools on the left-out problem with the frozen pieces tried first.

- It counts if a frozen piece gives a proof step that T1 and T2 did not find there.
- **At least 3 of 11:** the frozen library carries across problems; keep growing it, and run it on
  pool U1 and pool U2.
- **0:** the pieces are specific to their problems, as LEGO-Prover's learned lemmas mostly were.

## What this does not settle

- No test can make a method certain to work on problems it has not seen. A Lean proof settles the
  one problem it proves, and T5 measures reach on one family only.
- Whether a prover role uses what Q and C hand it is H17's question.
