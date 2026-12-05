# Can the grid find a proof's intermediate steps? Four experiments, set before they run

*Written and committed on 5 Dec 2026 before any of the four ran. The maintainer asked to research
each way of using the grid "to a good point", aimed at the most important and difficult part of
finding a proof, to cut the time to a proof several-fold.*

## The part to aim at

[lean-timing.md](lean-timing.md) read cycles C004 to C015. When the argument was right, Lean was
cheap: C005, C006 and C008 passed in their first round, and C011's one-line failure took one repair
turn ($0.86). The spend went where the argument was missing or wrong. The 48 prover files the gate
refused cost $42.28, two thirds of all prover spend. C012 and C015 ended unproved with the argument
found in English but not kept. C004, C010 and C012 pinned a statement of the wrong shape. So the
target is **the argument and its shape**: the key step a proof turns on, and which cases or rules
belong together. Lean is not.

## The material

- The 11 OEIS problems the loop has proved (`semagrams/a*.sgm`), each with an `insight:` line,
  written after the proof, that says what the proof turns on.
- The two it found an argument for but did not prove: C012 (A270222, Rule 131 and 16 more rules:
  eight dynamics) and C015 (A271286, Rule 337: the Ulam–Warburton automaton turned inside out).
- The cycle records `cycles/C001.md` to `C015.md`, with their spend.

**Blind programs.** A fresh agent that has not seen the semagrams, the trees, the cycle records or
this plan writes one plain program per problem, from the OEIS entry's name and its conjecture only:
the definition, computed the straightforward way, and the conjecture's two sides. For a cellular
automaton it writes `stage(t)` returning the background colour and the finite set of cells that
differ from it. The programs are checked against the OEIS terms before anything is scanned.

**The tracer, fixed now.** For a problem in n, it records for each n the final value of every
integer local of the definition, how many times each was assigned, and each one minus n. For a
cellular automaton it records for each stage t: the number of cells that differ from the
background, how many of those changed since stage t - 1 and since stage t - 2, how many lie on the
axes, and the radius of the pattern. Every column of at least 12 values goes through the grid with
a bank of up to 7 nodes and G1's scoring. Columns that merely restate the conjecture, or the
definition's own output, are dropped. The rest is the trace's digest.

**Judging.** Claude reads each digest beside the problem's `insight:` line (or the argument the
cycle record gives) and marks it **named** (a strong line states the fact the proof turns on, in
any form), **partly** (a line points at it for a reader who knows), or **not**. Every row is
reported with its lines, so the maintainer can mark it again.

## The four experiments

### A. The traced definition
Trace the 11 programs and judge each digest.

- **At least 4 of 11 named:** tracing reaches the key step without anyone understanding the
  problem first. Build it.
- **At most 1:** it does not; the quantity to scan has to be chosen by a role that understands
  the problem.
- **2 or 3:** trace, and let a role choose which columns to scan.

C012 and C015 are traced and reported too, and not counted.

### B. The problem's own building blocks
On the six problems in n (A084068, A173644, A245621, A248982, A249264, A249265): add the three
columns from A's trace with the strongest patterns as leaves of the bank, beside `n` and the
constants, chosen by that rule and by no one, and scan the target's terms again. A problem counts
if a strong identity the grid reports is, up to rewriting, a step of its proof: a node of its tree
or a lemma its semagram `uses:`. An identity that holds by unfolding the definition does not count.

- **At least 3 of 6:** worth building. **At most 1:** drop it.

### C. Where it breaks
Three claims that were nearly true, where the proof or the refutation needed to know where they
fail:

1. A249264: the entry's pattern fails first at a(986). Scan the n where n(5n - 3)/2 is
   triangular. It counts if the grid describes those n by a rule that gives the next ones.
2. C010: Rules 35, 43 and 59 were pinned as one. Trace all three. It counts if their digests
   differ for Rule 35 alone.
3. C012: 17 rules were pinned as one. Trace all 17 and group the rules whose digests agree. It
   counts if the groups are the eight dynamics the cycle record names, or a finer split of them.

- **At least 2 of 3:** worth building. **None:** drop it.

### D. The referee
A desk check of the records. List every step or statement the cycles record as wrong or
mis-shaped before Lean saw it (a false claim, a term from memory, a statement pinned on the wrong
shape), with the spend that followed it. For each, decide whether computing the claim's two sides
on small cases, or simulating, would have shown it was wrong before a prover started.

- **At least half caught:** build it; it is cheap. **Fewer than a quarter:** drop it.

### E. How many folds
From the cycle records: each cycle's spend, and what it was spent on. For each option, add up the
spend of the cycles whose blocker its experiment says it would have removed: the whole prove stage
for a missing argument it supplies, the provers after a wrong statement it catches. The estimate
is the total spend divided by what is left. It is an upper bound, because it assumes the provers
would have used what they were given. An option counts as a several-fold candidate only if its
estimate is at least 2. A measured answer needs H17's with-and-without cycles.

## What this does not settle

Whether the provers use what the grid hands them; that is H17. A is judged by Claude, with each
row shown for the maintainer to check. The 11 problems are mostly cellular automata and averaging
sequences, so a result here says little about other fields.
