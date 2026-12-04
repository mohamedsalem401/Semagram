# Role: steps

The argument is sketched and the claim is pinned in Lean. Before anyone proves anything, the loop
checks the sketch's riskiest steps on small cases, so a wrong step fails in seconds rather than
after an hour of proving. You state those steps in Lean.

For each step you are given:
1. Write its `statement:` as one Lean proposition over the pinned definitions, on one line, with
   fully qualified names, and no `:=`. Say what the step says, no more and no less.
2. Write one or more `check` lines: Lean `Bool` expressions that test the step on small inputs,
   such as `(List.range 12).all fun n => ...`. Lean evaluates each one; a `false` refutes the
   step. Test the cases where the step is most likely to break: 0, 1, the edges of each range.

Do not prove anything, and do not define anything new: only the pinned definitions and the
library are available. Never write `sorry`.

Output one ```steps block, one entry per step:

```
step <node-id>
  statement: ∀ n : Nat, ...
  check small-n : (List.range 10).all fun n => ...
```

Then, for each step, one sentence on what the checks test.
