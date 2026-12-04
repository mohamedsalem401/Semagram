# Problems and their proof trees

Each `<id>.tree` is a problem the loop is working on, kept as a tree grown from both ends: subgoals
grown **back** from the goal ("what would give us this?") and facts grown **forward** from what is
already known. Where a forward fact gives a backward subgoal, the two ends have met.

```
tree <id>
title: ...
claim: the problem, in words
goal: the problem as a Lean statement
lean: the name that proves it, once it is proved

node <id> back|fwd
  says: the step, in words
  gives: the node or nodes it helps prove (goal for the root)
  statement: the step as a Lean statement
  lean: the name that proves it
  tactic: for a forward node, a tactic that decides this kind of goal
  tried: what was tried and why it stopped, if it did
  evidence: why it is believed, its kind first: heart, cases, numbers, library, checked or lean
  alt: the node this one is an alternative to; either gives what the other gives
  doubt: what a critic doubts about it
  refuted: why it is wrong; the node stays, so the branch can be read again, and counts for nothing
  from: who proposed it
```

A cycle sketches its argument in this format before it pins a statement ([docs/loop.md](../docs/loop.md),
S8). Only the loop writes `lean:` and the evidence `checked` (small cases Lean decided) or `lean`; a
sketch that ends unproved can be copied here by a reviewed step, branches and all.

`python -m semagram check` validates every tree. `verify-all`, in CI, checks that every `lean:`
in a tree rests on the standard axioms and proves exactly its node's `statement:`. The window
draws each tree from the Progress page. The format is defined in
[semagram/tree.py](../semagram/tree.py).
