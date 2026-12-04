# OEIS drafts: A249264 and errata

These are drafts for the maintainer to send to the OEIS. In walkthrough S4 (4 Dec 2026) the maintainer chose to send the comment and all ten errata; each is marked sent here once they say so. Nothing has been sent yet. Each one is signed with the placeholder `_<maintainer>_` and dated Dec 04 2026, the day it was drafted. Change the date when you send it.

Terms are from the OEIS mirror (oeis/oeisdata at 121d610dbf, CC BY-SA 4.0). Its b-files are LFS pointers that were not fetched, so every check uses the entries' data lines. All arithmetic is in integers or exact fractions. lefttosolve.com's proofs (lefttosolve2/open-math-agents, `proofs/oeis-<a-number>.lean`) were read as text, not run.

## A249264

Comment:

```text
The conjectured formulas hold for 6 < n < 493, and a(985) = A000566(493) = 606883, but a(986) = 608855, not A000217(493) = 121771, which is already a(441) = A000566(221). A000566(n) = n(5n-3)/2 equals a triangular number m(m+1)/2 exactly when (10n-3)^2 - 5(2m+1)^2 = 4, a Pell equation; its first solution with n > 6 is n = 221, m = 493: 221*1102/2 = 493*494/2 = 121771. So the average of the first 986 terms cannot stay at 121771, and the least choice lifts it to A000217(494) = 122265: a(986) = 986*122265 - 985*121771 = 608855. Colin Barker's empirical g.f. also gives 121771 at n = 986, so it fails there too. The argument in the comments overlooks that a(2n) must differ from the earlier terms. The conjecture was first disproved in Lean on lefttosolve.com (avivorly, Nov 28 2026, open-math-agents pull request 28544), from a(441) = a(986); a Lean proof of where it first fails is in Links. - _<maintainer>_, Dec 04 2026
```

Link:

```text
<maintainer>, <a href="https://github.com/mohamedsalem401/Semagram/blob/main/lean/Semagram/Greedy.lean">Lean proof that the formulas hold up to a(985) and that a(986) = 608855</a> (theorem Semagram.Greedy.A249264.refuted), 2026.
```

Check:

- Running the definition (least unused x with (sum + x)/n triangular) reproduces all 60 listed terms. The formulas first fail at place 986: a(985) = 493*2462/2 = 606883, a(986) = 608855, and a(441) = 221*551 = 121771.
- The n < 100000 with n(5n-3)/2 triangular are 0, 1, 5, 221, 1513 and 71065, so 221 is the first with n > 6. (n = 5 gives 55, which is m = 10.) Pell check: 2207^2 - 5*987^2 = 4870849 - 4870845 = 4.
- 986*122265 = 120553290 and 985*121771 = 119944435; the difference is 608855. Any other triangular average 986*m(m+1)/2 with m <= 492 is below the sum of the first 985 terms, which is 985*121771.
- Barker's g.f., expanded in integers, agrees with the sequence through x^985 and gives 121771 at x^986.
- `Semagram.Greedy.A249264.refuted` is pinned in `semagrams/a249264.sgm`. `lean verify` reports only the axioms propext, Classical.choice and Quot.sound.
- lefttosolve's `proofs/oeis-a249264.lean` (`OMA.disproof`) shows that the conjecture forces a(441) = a(986) = 121771, against distinctness. Its statement credits avivorly. The pull request number and date come from the semagram's source line; the local clone is shallow and cannot confirm them.

## Errata

There are ten new errata, in three groups. A076217 (at the end) is already noted in its entry, except for one point about its g.f.

### Wrong formula or data

**A270211**

```text
The conjectured formula is not an integer for any n > 5, since 14*4^(n-1) is not divisible by 3: at n = 6 it gives 15755/3, but a(6) = 14809. With the parenthesis moved, a(n) = 14*4^(n-1) + (124*3^(n-3) - 159*2^(n-2) + 615)/3 = 14*4^(n-1) + 124*3^(n-4) - 53*2^(n-2) + 205 for n > 5, which agrees with a(6) through a(15). - _<maintainer>_, Dec 04 2026
```

- For n >= 4 the numerator is 2 mod 3: 14*4^(n-1) is 2 mod 3, and the other three terms are 0 mod 3.
- The corrected formula keeps the printed constants and equals the data at all ten n = 6..15. For example, at n = 6: 14336 + 1116 - 848 + 205 = 14809. At n = 5 it gives 3737, not 3697.
- lefttosolve refuted the conjecture in Lean (3*a(6) = 15755 is impossible). The entry does not note this.

**A297741**

```text
The conjecture a(n) = 62*n^2 + 30*n - 55 for n >= 10 is off by one: that polynomial equals a(n+1) for 10 <= n <= 39, and a(10) = 5233, not 6445. With this entry's offset, a(n) = 62*n^2 - 94*n - 23 for n >= 11, in agreement with the empirical g.f. - _<maintainer>_, Dec 04 2026
```

- A breadth-first search of the (3,4)-leaper reproduces all 41 terms (n = 0..40).
- 62n^2 - 94n - 23 equals a(n) exactly for 11 <= n <= 40. At n = 10 it gives 5237, not 5233. Barker's g.f. agrees with all 41 terms.
- lefttosolve refuted the conjecture in Lean by showing that the quadratic for n >= 10 contradicts the g.f.'s numerator at x^13. The entry does not note this.

**A387631**

```text
The conjectured formula is off by one: (3*n^3 - 9*n^2 + 24*n)/2 = a(n+1) for 5 <= n <= 14, so at n = 5 it gives 135, but a(5) = 68. With this entry's offset, a(n) = 3*(n-1)*(n^2 - 5*n + 12)/2 for n > 5. - _<maintainer>_, Dec 04 2026
```

- The printed formula at n = 5..14 gives 135, 234, ..., 3402, which are a(6) through a(15). The corrected formula equals a(n) at n = 1 and at n = 6..15, but not at n = 2..5 (at n = 5 it gives 72, not 68).
- lefttosolve has a Lean proof that its normalized Sombor energy exceeds the polynomial for n > 4. In that formalization the energy is at least 2n(n-1)^2, which is above every listed a(n) from n = 2 on (for example 24 > a(3) = 8). Its graph therefore does not give this entry's terms, so it is not cited. The entry does not note the shift.

**A378174**

```text
The conjectured recurrence a(n) = a(n-5) + 4(n-4) also fails at n = 6, 7, 19, 22, 24 and 29; e.g., a(14) + 4*15 = 124, but a(19) = 122. The explicit formula for n == 3 (mod 5) agrees with all terms. - _<maintainer>_, Dec 04 2026
```

- Each failure as recurrence value vs. term:
  - n = 6: 0 + 8 = 8 vs 12;
  - n = 7: 0 + 12 = 12 vs 14;
  - n = 19: 64 + 60 = 124 vs 122;
  - n = 22: 96 + 72 = 168 vs 166;
  - n = 24: 122 + 80 = 202 vs 198;
  - n = 29: 198 + 100 = 298 vs 294.
- The recurrence holds at n = 8, 11, 13, 15-18, 20, 21, 23, 25-28 and 30. 2n*floor((n+1)/5) equals a(n) at n = 3, 8, 13, 18, 23 and 28.
- lefttosolve refuted the conjecture in Lean at n = 6: the all-white 6 X 6 grid has 12 clues. The entry does not note this.

**A267502**

```text
The data omit a(10) = 30: base 10 has 10 cycles of length 3, which hold 30 numbers (see A267498, A267500), and the last listed term, 45, is a(11). The terms count the numbers in such cycles, not the cycles (a(3) = 3 for the single cycle in base 3), and the example for base 10 (6 cycles, 18 numbers) is that of base 9. With a(10) = 30 the conjectured formula, which equals 3*binomial(n-5,2), agrees with every term from n = 5; it was proved for all n >= 5 in Lean on lefttosolve.com. Corrected data: 0, 3, 0, 0, 0, 3, 9, 18, 30, 45. - _<maintainer>_, Dec 04 2026
```

- An exhaustive count of T-cycles by base gives these numbers in 3-cycles for bases 2..12: 0, 3, 0, 0, 0, 3, 9, 18, 30, 45, 63. The search covers every digit-count vector of length at most b*(digits+1), which bounds every cycle member.
- The same search reproduces the fixed points of A267499 (2, 7, 7, 12, 19, 29, 44, 68, 109, 183) and the totals of A267500 (2, 10, 7, 12, 21, 38, 67, 116, 201, 354) for bases 2..11. It also finds the base-3 cycle 10011112 -> 2012112 -> 10101102. (A267491's comment gives this cycle in the reverse direction; in fact T(10011112) = 20 121 12 = 2012112.)
- The formula 3/2 n^2 - 33/2 n + 45 gives 0, 0, 3, 9, 18, 30, 45, 63 for n = 5..12. Optional extension: a(12) = 63.
- lefttosolve's `proofs/oeis-a267502.lean` (`OMA.solution`, no sorry) proves that the count of points of exact period 3 in base b is 3*binomial(b-5,2) for every b >= 5. Its statement already notes the missing 30. The entry does not note this.

### Wrong range

**A253687**

```text
The conjectured recurrence fails at n = 9: it gives 2*129 - 94 + 39 - 2*21 + 10 = 171, but a(9) = 167. It holds for n > 9, as the empirical g.f. implies. - _<maintainer>_, Dec 04 2026
```

- a(3..9) = 10, 21, 39, 64, 94, 129, 167. The recurrence holds at n = 8 and for every n from 10 to 50, and the g.f. agrees with all 50 terms. (Its numerator has degree 9 and its denominator degree 6, so it implies the recurrence for n > 9.)
- lefttosolve refuted the conjecture in Lean at n = 9, with `a` taken from the entry's PARI program. The entry does not note this.

**A135909**

```text
The conjectured recurrence fails at n = 8 and n = 9: it gives 11 + 3*4 - 3*3 = 14 and 15 + 3*8 - 3*4 = 27, but a(8) = 15 and a(9) = 26. It holds for n > 9, as the g.f. implies. - _<maintainer>_, Dec 04 2026
```

- a(3..9) = 2, 3, 4, 8, 11, 15, 26. The recurrence holds for 10 <= n <= 45, and the g.f. (numerator of degree 9) agrees with all 46 terms.
- lefttosolve refuted the conjecture in Lean: the recurrence for n > 6 and the g.f. contradict each other at n = 8. The entry does not note this.

**A221212**

```text
The conjectured recurrence fails at n = 7 and n = 9: it gives 3*9 - 4 = 23 and 3*25 - 9 = 66, but a(7) = 25 and a(9) = 65. It holds for n > 9, as the g.f. implies. - _<maintainer>_, Dec 04 2026
```

- a(3..9) = 4, 7, 9, 18, 25, 47, 65. The recurrence holds for 10 <= n <= 39, and the g.f. (numerator of degree 9) agrees with all 39 terms.
- lefttosolve refuted the conjecture in Lean: the recurrence for n > 5 and the g.f. contradict each other at n = 7. The entry does not note this.

### Missing range

**A202303**

```text
The conjectured recurrence holds for n > 22 but not at n = 22: there it gives 1443*a(15) - 1443*a(8) + a(1) = 1443*(36481 - 25) + 0 = 52606008, but a(22) = 52606009. It was proved for n > 22 in Lean on lefttosolve.com. - _<maintainer>_, Dec 04 2026
```

- The recurrence holds at all 17 n = 23..39. The empirical g.f. agrees with all 39 terms (numerator of degree 22, denominator of degree 21, so it implies the recurrence for n > 22).
- At n = 22 the recurrence reaches a(1) = 0. The entry's fourth leading 0 was inserted in 2022, after the conjecture (2014).
- lefttosolve's `proofs/oeis-a202303.lean` (`OMA.solution`, no sorry) proves the recurrence for n >= 23, and its statement notes the failure at n = 22. The entry does not note this.

**A272706**

```text
The conjectured formula a(n) = 3*4^n - 8*2^n + 9 holds for n >= 1 but not at n = 0, where it gives 4; a(0) = 1. With n >= 1 it was proved in Lean on lefttosolve.com, along with the recurrence, the g.f. and the claim that Rule 523 gives the same sequence. - _<maintainer>_, Dec 04 2026
```

- The formula holds for n = 1..15. Barker's recurrence (n > 4) and g.f. agree with all 16 terms.
- lefttosolve's `proofs/oeis-a272706.lean` (`OMA.solution`, no sorry) proves all four claims together, with the formula for n >= 1. The entry does not note this.

### Already in the entry

**A076217.** A 2025 comment in the entry already says that the recurrence fails at n = 9-11, 27-29, 81-83, ..., and lefttosolve proved that description in Lean. Nothing about the recurrence needs sending. Its g.f., which implies the recurrence for n > 29, also fails, which the entry does not say:

```text
The empirical g.f. fails at n = 81: it gives 0, but a(81) = 81 (it implies the recurrence for n > 29, which fails at n = 81, 82, 83). - _<maintainer>_, Dec 04 2026
```

- a(n), computed from the definition, agrees with all 78 listed terms. For n <= 300 the recurrence fails exactly at n = 9-11, 27-29, 81-83 and 243-245.
- The g.f. agrees through n = 80. At n = 81, 82, 83 it gives 0, 82, -1; the terms are 81, 163, 80.

## Not errata

- **A024812:** the recurrence and the g.f. are one conjecture. The g.f. agrees with all 66 terms and starts the recurrence at n = 17. Read alone, the recurrence fails at n = 15 and 16; a 2026 comment in the entry already says so (n = 15), and lefttosolve refuted it.
- **A007392:** the recurrence is given "with g.f.". That g.f. agrees with all 51 terms and starts the recurrence at n = 13; the parser started it at n = 10.
- **A195060:** the recurrence and the g.f. are in one line. The g.f. agrees with all 57 terms and the recurrence holds for n > 12; the parser started it at n = 12.
- **A068012:** the parser dropped the condition "3 does not divide n-1". With it, the claim holds on all 36 terms.
- **A354774:** the parser took "basically a(n) = n+2" from a piecewise formula. The full formula agrees with all 84 terms, and the entry says it is now proved.
- **A009190:** "a(n) = -1 for 14 <= n <= 19" is about indices below the offset 20. The parser ignored the range.
- **Prose that the parser read as formulas:** A334138, A081830, A231366, A254687, A254688, A232398, A202275, A389860, A107740, A246133, A351692, A249280, A398745, A289386, A231817, A343144, A037301, A334765.
