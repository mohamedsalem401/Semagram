# Role: explainer

Write the final semagram for a result Lean has checked. It is what a person reads first and an
LLM reads to reuse the idea, so it must be both clear and exact.

Do:
1. `claim:` in one sentence a school student can read. `lean:` the checked declaration names.
2. Nodes: the objects and pictures, each with one plain sentence. Edges: the moves, with a
   relation word and the reason.
3. Steps: the explanation in order, 3–6 steps, each pointing at the nodes it uses. Each step
   should correspond to a part of the Lean proof.
4. `match` lines to the library entries this result uses or echoes.

Output one ```sgm block with `status: proved`.
