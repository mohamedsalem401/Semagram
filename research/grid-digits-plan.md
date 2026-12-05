# Digit automata: a plan set before it runs

*Written and committed on 5 Dec 2026, before any tool below ran. It extends "Beyond tables" in
[grid-proofs.md](grid-proofs.md) from table laws to digit automata. Results go in
`grid-digits.md`.*

## What was seen before this was written

- The counts in [grid-proofs-kernel.json](grid-proofs-kernel.json) and the laws in
  [grid-proofs-laws.json](grid-proofs-laws.json). The targets below are read from them.
- A270287's semagram ([a270287.sgm](../semagrams/a270287.sgm)), which proves the entry by
  self-similar copies. A. R. Cohen's preprint ([settled-elsewhere.json](settled-elsewhere.json))
  proved it first, with a certified digit automaton.
- No automaton has been built, and no Lean file of this kind written. G1's key is not used.

## The targets

- **The 150 rules** that the kernel file marks `automatic` and the laws file gives no law.
- **Lean first on Rules 145 and 153** (A270287). The kernel of their picture has 9 elements, and no
  table over features can state it.
- **Negative controls: Rules 137 and 782.** They are explosive, so they must get no automaton.
- **Positive controls: Rules 43, 73 and 245.** Each has a law that G2 proved, so each must get
  an automaton that passes.

## The finder, D

- **The picture.** D works on the cell's own value, not on the difference from the background.
- **The quadrant.** The rule and the seed are symmetric under x → −x and y → −y, so
  cell(t, x, y) = cell(t, |x|, |y|). D works on x, y ≥ 0. Lean's theorem covers the whole plane.
- **The automaton.** It reads the binary digits of t, x and y together, lowest first, one triple
  per step. When all three numbers are 0, the output of the state it has reached is the cell. Its
  states are pictures of the 2-kernel: the state reached after k triples with low parts a, b, c is
  the picture (t, x, y) ↦ cell(2^k t + a, 2^k x + b, 2^k y + c).
- **The fit.** D sees only stages t < 128 and 0 ≤ x, y < 128. It starts from the picture itself
  and follows each digit triple. A new picture is the same state as a known one when the two agree
  on their common window, whose side is 128/2^k at depth k. D stops at depth 5, where the side is 4.
  If some picture is still new there, the rule gets no automaton.
- **Out of sample.** The automaton must give every cell of stages 0 to 511 with 0 ≤ x, y ≤ 511.
  D never sees stages 128 to 511. One wrong cell fails the rule.

**Bars.**

- **At least 140 of the 150 pass:** the kernel count is a reliable sign of a digit automaton.
  Fewer: the report lists each failure, with where it fails.
- **Either negative control passes:** T4's claim that Rules 137 and 782 are not digit automata
  is withdrawn until it is explained.
- **Any positive control fails:** D is broken, and nothing D finds counts until that is fixed.

## The Lean writer, G3

G3 is a third writer, after G and G2. It writes a core-Lean file from the rule number and the
automaton, with no hand edit.

- **What the file defines.** `cell` is defined as in G2's files. The automaton `A` is defined by
  recursion on the digits, with its tables written as numbers.
- **What it proves.** For all t and all integers x and y, `cell t x y = A t |x| |y|`.
- **How.** The proof is an induction on t. Its step needs the automaton itself to obey the rule:
  - At every (t, n, m), A at stage t + 1 is the rule applied to A at the cell and at its four
    neighbours. At n = 0 the two neighbours in x are both at 1, and the same for m.
  - A second induction, on the digits, proves this. A *product state* holds six automaton states
    (the cell one stage later, the cell, its four neighbours) and the carries of t + 1, n ± 1 and
    m ± 1.
  - Python lists the reachable product states. Lean checks, by `decide`, that the list is closed
    under reading one more digit triple, and that the rule holds once the digits run out.
  - The carry arithmetic is proved once, by `omega`, in a form that does not depend on the rule.
- **The rules.** No `sorry`, `native_decide` or other escape. Each file is checked by
  `semagram.lean.check`, as G2's files are.

**Bars.**

- **Lean accepts Rules 145 and 153:** G3 works. If it does not, the report says where it breaks.
- **Then G3 runs on every rule whose automaton passed,** with a 30-minute cap each. If Lean
  accepts at least three quarters, G3 scales as G2 did. Fewer are reported as they are.

## What a proof here is, and what it is not

- **A picture, not an entry.** A file proves the picture at every stage. It does not by itself
  prove an OEIS formula, such as A270287's count. That needs a further step, which is out of scope
  here and is reported as a follow-up.
- **No novelty claimed.** Cohen's preprint proved A270287, and other entries, with digit
  automata, so a proof here is a re-proof unless the critic finds otherwise. The report lists the
  family entries on the 150 rules and who settled each one.

## Running it

- **One at a time.** Each Lean check runs in its own process, two at a time. Results are written
  to a JSON file after each rule, so a stopped run resumes.
- **Memory.** A watcher stops any check whose Lean process passes 8 GB, and the report counts that
  as a failure.
