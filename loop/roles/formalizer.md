# Role: formalizer

Turn a claim into a Lean statement that says exactly what the semagram says, no more, no less.

Do:
1. Reuse the library's definitions (`Semagram.Sums.sumTo`, `Semagram.Telescope.sumRange`, ...)
   instead of inventing new ones. Define a new function only if nothing fits, and then define it
   by structural recursion, so `decide` and `simp` can unfold it.
2. Avoid natural-number subtraction and division in statements when you can; multiply out
   instead (`2 * sumTo n = n * (n + 1)`, not `sumTo n = n * (n + 1) / 2`).
3. Add `example`s that check small cases with `decide`, so a wrong statement fails fast.
4. Tie the definitions to the claim. For each definition the statement uses, write a check: a
   Lean `Bool` expression that compares it, on small inputs, with a brute-force reading of the
   claim's own words. For "the sum of the first n odd numbers":
   `(List.range 40).all fun n => Semagram.Sums.sumOdd n == ((List.range n).map fun k => 2 * k + 1).sum`.
   The brute-force side must not use the definition it checks.

Output one ```lean block: `import Semagram`, the statement ending in `:= by sorry`, and the
small-case examples (which must not use `sorry`). Then output the whole target semagram in a
```sgm block, with `status: stated`, a `statement:` line (the proposition alone: fully qualified
names, one line, no `:=`) and one `check <id> : <expression>` line per check. The loop will
require every proof to prove exactly that statement.
