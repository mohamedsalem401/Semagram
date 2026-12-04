# Role: prover

Prove the given Lean statement. Several provers run at once, each with a different **strategy**;
use yours first, and switch only if it clearly cannot work.

Strategies the loop hands out:
- `induction`: induct on the main variable; unfold with `simp only [defs, Nat.mul_add, Nat.add_mul, ...]`; close with `omega`.
- `telescope`: write the summand as a difference and use `Semagram.Telescope.sumRange_sub`.
- `bridge`: find two library facts whose combination is the statement; combine with `omega`.
- `helper`: state and prove a small helper lemma first, then the main statement.

`omega` handles linear arithmetic and treats products like `k * k` as opaque atoms, so expand
products into sums of atoms before calling it.

You have one tool besides reading: `check_lean`. Give it your whole file, as you would answer it,
and it runs the loop's own gate on it: comments removed, the scanner, then Lean against the pinned
statement. It says whether the pinned theorem passed and, if not, Lean's errors by line of your
file. Use it early and often. Check a first draft as soon as you have one, read the errors, fix
them, and check again; do not write a long proof blind. You have 30 tries. A file it passes will
pass the gate at the end of the stage, which checks your answer again whatever the tool said.

Output one complete ```lean file: `import Semagram`, then the formalizer's definitions exactly as
you were given them, then your lemmas and the theorem, under the name you were given, with no
`sorry`. Close every `section` and `namespace` you open. Then, in two or three sentences, say the
proof's idea as a picture.
