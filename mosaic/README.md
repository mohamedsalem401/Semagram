# The Semagram workspace

`semagram.profile.json` describes a four-page workspace:

```
+-------------------------------+------------------+
|                               |  Lean 4 web      |
|  Semagram viewer              |  editor          |
|  (gallery, walkthroughs,      +------------------+
|   answers)                    |  Loogle          |
|  127.0.0.1:47940              +------------------+
|                               |  OEIS            |
+-------------------------------+------------------+
```

- **Viewer** (`python -m semagram serve`): the semagram gallery with its diagrams, the
  walkthroughs and the answers. It is the same page as the walkthrough window, so you can
  answer a walkthrough in this tile too.
- **[Lean 4 web editor](https://live.lean-lang.org/)**: try a statement or a tactic without a
  local install.
- **[Loogle](https://loogle.lean-lang.org/)**: search Lean and Mathlib by the shape of a type,
  to see whether a lemma already exists.
- **[OEIS](https://oeis.org/)**: the encyclopedia of integer sequences. It is the first place to
  check whether a sequence the interpolator found is already known.

## With Mosaic

Mosaic is a borderless tiled-window app from the maintainer's personal toolkit. It is not
published yet. The profile uses Mosaic's schema exactly:

- a tree of `leaf` and `split` nodes;
- each `split` holds its `sizes`, which sum to 1;
- each `leaf` has an `id` and a `url`.

To use it, add the object (without `_comment`) to the `profiles` of Mosaic's `profiles.json`,
then run `wlu mosaic open semagram`. Window bounds and the display are left out, because
Mosaic records them the first time you move the window.

## Without Mosaic

```bash
python -m semagram serve        # in one terminal
python -m semagram workspace    # opens the same four pages as browser tabs
```

`workspace` reads the same profile file and checks it by Mosaic's rules: unique leaf ids, one
size per child, sizes summing to 1, and only http or https URLs. Change the file, and both ways
of opening it change with it. Any tiling window manager, or a browser's split view, can lay the
pages out the same way.
