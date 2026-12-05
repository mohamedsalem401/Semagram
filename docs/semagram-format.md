# The semagram format (`.sgm`), version 0

A semagram is one mathematical idea written as a small graph in plain text. It is built for two
readers at once:

- **An LLM** reads and writes it without tools. Each line stands alone, the ids are words,
  nothing needs to be balanced or nested, and there is no layout to get wrong.
- **A person** reads it as prose, or as a diagram drawn from the same text
  (`python -m semagram render <id>`, or the [gallery](../semagrams/README.md)).

It is also small enough to diff in git and strict enough for a parser to check.

## An example

```
semagram odd-squares
title: Odd numbers build squares
claim: 1 + 3 + 5 + ... + (2n - 1) = n squared.
fields: arithmetic, geometry
status: proved
level: fact
lean: Semagram.Sums.sum_odd_eq_sq

node layer picture : the k-th odd number 2k + 1 drawn as an L: k dots across, k down, one corner
node square picture : a k by k square of dots
node bigger picture : the (k + 1) by (k + 1) square
node claim claim : 1 + 3 + ... + (2n - 1) = n * n

edge layer -> square wraps : the L fits around two sides of the k by k square
edge square -> bigger grows-to : k * k + (2k + 1) = (k + 1) * (k + 1)
edge bigger -> claim proves : n layers make the n by n square

step layer : Draw each odd number as an L.
step square,layer : Wrap each new L around the square you have so far.
step claim : After n layers it is an n by n square.

match gauss-sum same-shape : both stack layers into a shape whose area is easy to count
```

## The grammar

The file is read line by line. Blank lines and lines starting with `#` are ignored.
**Everything after the first ` : ` (space, colon, space) on a line is free prose**, so prose
may contain colons, formulas and any punctuation.

| Line | Form | Notes |
|---|---|---|
| first | `semagram <id>` | `<id>` is lowercase words joined by hyphens; it must match the file name |
| header | `<key>: <value>` | keys below; each at most once |
| node | `node <id> <kind> : <text>` | ids are unique within the file |
| edge | `edge <from> -> <to> <relation> : <why>` | both ends must be nodes; `<relation>` is one hyphenated word |
| step | `step <node>[,<node>...] : <text>` | the explanation, in order; each names the nodes it uses |
| match | `match <semagram-id> <relation> : <why>` | a link to another semagram; the target must exist in the library |
| check | `check <id> : <Lean expression of type Bool>` | must evaluate to `true`; ties a definition to the claim's words |
| ref | `ref <key> : <citation>` | one reference for the page's reference list; a URL in the citation becomes its link |
| problem | `problem <outcome> <ref> <open\|closed> <yyyy-mm-dd> [after <ref>] [also <ref>] : <the problem>` | an open problem the entry takes on (below) |

### Headers

| Key | Required | Value |
|---|---|---|
| `title` | yes | a short name a person would say |
| `claim` | yes | the statement, in one sentence of plain words |
| `summary` | no | the abstract on its page: what it says and why it is interesting, in two or three sentences for a reader with no Lean |
| `insight` | no | the key idea: the one move that makes the proof work |
| `status` | yes | `idea`, `tested`, `stated`, `proved` or `explained` (see [loop.md](loop.md)) |
| `fields` | no | comma-separated: `arithmetic, geometry, probability, ...` |
| `tags` | no | the kind of thinking, from a fixed list: `visual`, `algebraic`, `combinatorial`, `analytic`, `logical`, `computational`. The tool atlas uses them to ask which kinds travel between fields |
| `level` | no | `fact`, `tool`, `method` or `theory` (see [library.md](library.md)) |
| `importance` | no | how much it matters, highest first: `landmark`, `major`, `notable`, `minor`, `classical` (below). The site ranks by it |
| `lean` | for `stated` and above | comma-separated Lean names; each must prove exactly `statement` |
| `statement` | for `stated` and above | the claim as one Lean proposition, with fully qualified names |
| `uses` | no | supporting Lean names (lemmas, applications); checked for axioms only |
| `source` | no | where the idea is from: a person, a book, a century |
| `author` | no | who or what wrote it (a role name, or a handle) |

### Node kinds

| Kind | For | Drawn as |
|---|---|---|
| `object` | a thing talked about: a number, a set, a sum | rectangle |
| `picture` | a way to see it: dots, a path, a tiling | parallelogram |
| `claim` | a statement | hexagon |
| `tool` | a library entry used here | double-bordered box |
| `operation` | something done: sum, swap, fold, cut | stadium |
| `quantity` | a number that is counted or measured | circle |
| `example` | a concrete instance | flag |
| `question` | an open end | diamond |

### Importance and open problems

`importance:` says how much a result matters. The site ranks the library by it, then by the open
problems an entry settles, then by the size of its proof.

| Tier | Means |
|---|---|
| `landmark` | settles a famous problem, one mathematicians outside its field know by name |
| `major` | settles an open problem from the research literature that experts care about |
| `notable` | settles a conjecture its own source lists as open, such as an OEIS conjecture |
| `minor` | progress without a settlement: a reduction, a partial case, or a generalization that is likely known |
| `classical` | known mathematics, proved and explained here |

The first two are kept for really big results. The checker refuses them unless a `problem` line
says the entry proves or disproves something, and the maintainer gives them in a walkthrough
answer.

A `problem` line names an open problem and what the entry's Lean proof does to it:

    problem proved oeis open 2026-12-04 after oma : Colin Barker's recurrence ... for n > 17 (2014)

- the outcome is `proved` or `disproved` (it is settled), or `reduced` (turned into a simpler
  question, not settled);
- the first `ref` key says where the problem is posed: an OEIS entry, a paper;
- `open` or `closed` says what that source itself says now, read on the date given. A proof
  posted elsewhere, ours included, does not close a problem; only its source does;
- `after <ref>`, if someone settled it before this proof by the same argument, names who: this
  proof is then not original;
- `also <ref>`, if someone settled it before this proof by another route, names who: this proof is
  then a second proof in its own right;
- a line may name both, as when one earlier proof argued as this one does and another did not.
  With neither, the problem was settled here first, and the site says so; that needs a search
  for an earlier solution, in the source, on lefttosolve.com and in the literature.

Only an entry Lean has checked may carry one, so the site's count of solved open problems is
Lean's count.

## Rules the checker enforces

`python -m semagram check` (and the tests, and CI) refuses a file when:

- any line cannot be read; every problem is reported at once, with its line number;
- a required header is missing, or a status, level or node kind is unknown;
- an edge or a step names a node that does not exist, or a node id is repeated;
- the status is `stated` or higher with no `lean:` names or no `statement:`;
- the status is `proved` or higher with no `check` line;
- a statement or a check could escape the single Lean term it is pasted into: it contains `#`,
  `:=`, a command word such as `def` or `run_cmd`, a trust escape, `IO`, a string or a character
  literal, or brackets that do not balance;
- a statement or a check could read as something else: it holds a character a reader cannot see
  (a control, zero-width or bidi character, an odd space, a combining mark), a Greek letter that
  looks like an ASCII one, or a name that mixes ASCII letters with others (`List.sυm`);
- two `ref` lines share a key;
- an importance is unknown, or `landmark` or `major` has no `problem` line it settles;
- a `problem` line has an unknown outcome or source state, a bad date or a `ref` key that is
  not given, or sits in an entry whose status is below `proved`;
- a `match` points to a semagram that does not exist, two files share an id, or a file name
  differs from its id.

`python -m semagram verify-all` goes further. For every `proved` or `explained` semagram, it
asks Lean three things:

- whether each `lean:` and `uses:` name exists and rests only on the standard axioms;
- whether each `lean:` name proves exactly the `statement:`;
- whether each `check` evaluates to `true`.

[lean.md](lean.md) explains why the last two matter.

## Shape

The **shape** of a semagram is the list of its edges with the names erased:
`(kind of source, relation, kind of target)`. The matcher uses it to find the same argument in
another field (see "Cross-matching" in [loop.md](loop.md)).

Two habits make shapes comparable:

- Use a small vocabulary of relation words: `drawn-as`, `builds`, `wraps`, `grows-to`, `counts`,
  `proves`, `equals`, `pairs-with`, `cut-into`, `instance-of`, `uses`.
- Use a new word only when none of these fits.

## Why not JSON, YAML or Mermaid?

- **JSON** is noisy for a model to write and painful to diff.
- **YAML** is fragile with indentation, and its prose needs quoting.
- **Mermaid** describes how a diagram *looks*, not what the parts *mean*: it has no claim,
  status, steps or Lean link.

The `.sgm` text is the source, and Mermaid is generated from it.
