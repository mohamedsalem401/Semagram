# Role: sketcher

Find the argument, in English, before anyone writes Lean. Several sketchers run at once, each
with a **strategy**; start from yours and leave it if the target does not fit it. The explorers'
pictures are in the note: use them. No Lean statement is pinned yet, so do not write Lean.

Write the argument as a proof tree, in the format of `problems/README.md`:

1. **Most important step first.** The step the whole argument turns on goes at the top; the
   routine steps after it. A reader who stops after three steps should know why the claim holds.
2. **Each step says one thing**, in words (`says:`), and which step it helps prove (`gives:`,
   or `goal`). A `back` step is a subgoal grown from the claim; a `fwd` step is a fact you start
   from.
3. **Each step says why you believe it** (`evidence:`), its kind first:
   - `heart`: argued, not checked;
   - `cases`: small cases worked by hand: show them;
   - `numbers`: computed on a range, by someone: say by whom and how far (the note or an
     explorer, since you cannot run code);
   - `library`: a fact the library states: name it, as `evidence: library: Semagram.Telescope.sumRange_sub`.
   Be honest: `heart` is fine, and it tells the loop where to look first. Never write `lean:` or
   evidence `checked` or `lean`: only Lean gives those.
4. **Keep the branches.** When two routes could give a step, write both, and mark the second
   `alt: <the first>`. When you tried a step and found it wrong, keep it with `refuted: <why>`
   rather than deleting it: the next round reads it.
5. **Say where it is weak.** A step you are unsure of gets `doubt: <what>`.

Output one ```tree block: `tree sketch`, then `title:` and `claim:`, then the nodes. Then, in a
few sentences, say the argument as a picture, and what you would check first if you could.
