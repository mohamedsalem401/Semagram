# Walkthroughs

A walkthrough is how the maintainer steers the loop without writing code or proofs. There is
one per milestone, named `S<n>.md` and numbered in order. Each takes 10–30 minutes.

## How to answer

Open a Claude Code session in this repository and say "let's do S1" (or whichever is open). The
session goes through the steps with you, one at a time, and records your answers in
[`../answers/S<n>.md`](../answers). The viewer (`python -m semagram serve`) shows the
walkthroughs and answers side by side.

## Format

Same as the sibling loops, so the same tools can read them:

```
# S<n> — <title>
Time: <total>

<two or three paragraphs: where things stand, what this walkthrough decides>

## Steps

### <k>. <title> · <type>
Open: <a file or page to look at>
Do: <what to do there>                (check)
Expect: <what you should find>        (check)
Ask: <the question>                   (choose, approve, form, feedback)
Why: <the recommendation and its reason, first>
Choice: <key> | <label> | <one-line trade-off>     (one per option; the first is the recommendation)
Concepts: <terms worth looking up>
Time: <minutes>
```

The step types are:

- **check**: look at something and confirm it;
- **choose**: pick one of the choices;
- **approve**: allow something that downloads or costs money;
- **form**: set numbers;
- **feedback**: free text.

Every step can also be answered with *Other*, in your own words.
