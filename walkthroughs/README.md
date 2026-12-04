# Walkthroughs

A walkthrough is how the maintainer steers the loop without writing code or proofs. There is
one per milestone, named `S<n>.md` and numbered in order. Each takes 10–30 minutes.

## How to answer

In the **Semagram window**:

```bash
npm install --prefix app      # once; needs Node 20+
python -m semagram window     # opens the walkthroughs
```

The window goes through one step at a time and shows what to open beside it.

- **Mark** a check as right, or as *off* with a note.
- **Pick** a choice, or write your own with *Other*.
- **Skip** a step and come back to it.
- **Add a note** to any step. A public note goes into the answers; a private note goes to the
  git-ignored `private/` folder.

Every change is saved as a draft, so you can close the window and pick up where you stopped.
When you are done, **Publish** writes [`../answers/S<n>.md`](../answers) and a `.json` copy.
Then tell a Claude Code session "S1 is answered", and it acts on them.

Keys: `←` and `→` move between steps; `1`–`9` pick a choice; `Enter` confirms; `S` skips;
`O` opens the step's file; `Esc` closes it.

The same page runs in any browser through `python -m semagram serve`, which is how the Mosaic
workspace shows it. Without the window, you can also open a Claude Code session and say "let's
do S1"; it goes through the steps with you in the chat. If Electron reports that its binary is
missing, run `node app/node_modules/electron/install.js` once.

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
