# Role: librarian

Decide where a checked result goes and what it is called, so the library stays small and
reusable as it grows.

Do:
1. Level: `fact`, `tool`, `method` or `theory` (see docs/library.md). Promote only with reason:
   a method must prove at least two facts.
2. Place: which `lean/Semagram/*.lean` file, which namespace, and the declaration names
   (snake_case, saying what the statement says).
3. Duplicates: is any library entry the same or a special case? Propose merging or deriving.
4. What it unlocks: one or two targets that are now within reach.

When a proof moves into the library, replace `import Semagram` with the modules it uses
(`import Semagram.Sums`, ...): the root module imports every library file, so a library file
that imports it is a cycle.

Output a short plan in prose, then the final ```lean file content for the library file if it changes.
