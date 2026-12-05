"""`python -m semagram <command>`: the loop's command line. Every command prints plain text or JSON.

Commands:
  check                     validate every semagram in semagrams/
  render <id> [--sgm]       print a semagram as Mermaid (or as canonical .sgm text)
  gallery                   regenerate semagrams/README.md (Mermaid diagrams GitHub can draw)
  match <id>                rank library entries by shape overlap with <id>: cross-match candidates
  guess <numbers...>        fit an exact polynomial to a sequence (Newton's differences)
  grid scan <numbers...> [--offset K] [--depth D] [--nodes a,b,..]
                            look for patterns in a sequence: views against a bank of expressions of up
                            to D nodes (default 6) over the chosen node-functions, and linear
                            recurrences; prints the strongest groups of hits (needs numpy)
  grid key [--g1] [--corpus DIR]
                            write research/grid-key.json: the OEIS conjectures that are formulas and
                            hold on every known term, with their terms; --g1 writes G1's key
                            (research/grid-key-g1.json), formulas the OEIS states as known
  grid trial [--key g1|g0] [--depth D]
                            the grid's blind test G1 against the bars of research/grid-g1-plan.md:
                            writes research/grid-g1.*, or on G0's key, as practice,
                            research/grid-g1-on-g0.* (needs numpy; 9 nodes takes about 20 GB)
  lean build                build the Lean library, and lean-mathlib/ once its Mathlib is fetched
  lean check <file.lean|->  compile Lean text, print JSON (--mathlib: in lean-mathlib/)
  lean verify <name...>     check declarations rest only on Lean's standard axioms, print JSON
  verify-all                verify every `lean:` name of every proved semagram (the CI gate)
  atlas [--corpus DIR]      count the tools each field of Mathlib uses: writes atlas/ (Mathlib read as text)
  papers fetch [--set S] [--since DATE]
                            harvest arXiv metadata (math, since 2024-12-01) to .semagram/corpus/arxiv/
  papers [--set S] [--since DATE]
                            count the tools papers name, per field: writes atlas/papers.* (counts only)
  oeis [--corpus DIR]       find the OEIS's conjectures, test them on the terms, rank them:
                            writes research/oeis-conjectures.* (the OEIS mirror read as text); entries
                            settled on lefttosolve.com (when its proofs are in the corpus) or in
                            research/settled-elsewhere.json go last
  agents [--corpus DIR]     count the tactics in lefttosolve.com's AI-written Lean proofs, against
                            Mathlib: writes atlas/agents.* (proofs read as text, never run)
  metamath [--corpus DIR]   what each proof in Metamath's set.mm uses, field by field: borrowing,
                            the most used results, what rests on choice: writes atlas/metamath.*
  afp [--corpus DIR]        the proof methods of Isabelle's Archive of Formal Proofs, by topic,
                            against Mathlib: writes atlas/afp.* (theories read as text, never run)
  prose                     ProofWiki's proofs in prose (NaturalProofs): fields, methods named in words,
                            exact borrowing, beside Mathlib and set.mm: writes atlas/prose.*
  provers                   Rocq's Mathematical Components and HOL Light read as text: tactics by field,
                            automation, AI-written against human-written: writes atlas/provers.*
  isabelle                  Isabelle's own HOL library read as text, field by field beside the AFP:
                            writes atlas/isabelle.*
  history                   seven Mathlib releases about six months apart, read as the atlas reads
                            Mathlib: automation and tactics over time: writes atlas/history.*
  projects                  Lean research projects outside Mathlib (FLT, PFR, Carleson, ...) read as
                            text: open theorems, automation, what they borrow: writes atlas/projects.*
  retro                     nine of those projects' main theorems read backwards, down their lemma
                            trees: shape, methods by depth, what the atlas would have suggested:
                            writes atlas/retro/
  news [--check]            rank the news in loop/news.json by tier into NEWS.md (--check: is it current?)
  libraries                 every digest on one page, and what holds across libraries (from the
                            digests' JSON only): writes atlas/libraries.*
  conjectures [--corpus DIR]
                            formal-conjectures' open and solved problems by subject and source,
                            against lefttosolve.com's proofs: writes atlas/conjectures.*
  swarm plan <target> <jobs> [--note TEXT] [--model M]
                            write one cycle's job prompts, e.g. jobs = imaginer:geometry,matcher@haiku;
                            M = funnel (default: each role on its tier), or opus, sonnet, haiku for all
  swarm run <cycle-dir> [--parallel N]
                            run a planned cycle with Claude Code and check every answer with Lean
  cycle <target> [--lenses L,..] [--strategies S,..] [--model M] [--repairs N] [--escalate]
        [--budget USD] [--timeout S] [--parallel N] [--note TEXT] [--second-proof TEXT] [--dry-run]
        [--sketch-rounds N] [--sketchers N] [--early N] [--sketch-share F]
                            run a whole cycle unattended: a web search for an earlier proof, then
                            explore, sketch the argument as a proof tree (S8; --sketch-rounds 0: none),
                            state, check its riskiest steps on small cases, prove (provers may run
                            the gate as they work; repair rounds are fed Lean's errors), judge,
                            explain, with Lean gating each stage;
                            writes .semagram/cycles/C<n>/ with report.md and review.md (walkthrough steps).
                            A target naming an OEIS entry proved elsewhere needs --second-proof TEXT:
                            what the earlier proof is; the cycle then aims at a clearer one
  cycle --resume <cycle-dir> [--budget USD] [--timeout S] [--second-proof TEXT]
                            carry on a stopped cycle; jobs that answered are not run again
  lean-tool --cycle <dir> --job <id>
                            the Lean check a prover job runs while it works: an MCP server on stdio,
                            started by Claude Code for that job, not by people
  serve [--port N]          the local server: gallery, walkthroughs, answers
  window [--shot FILE]      the desktop window (Electron, in app/): walkthroughs step by step
  walkthroughs check        check every walkthrough's format
  docs-check                every relative link in the Markdown files points at a real file
  holes list                every hole of the library: each `have name : T := by` block and bullet
  holes replay [--workers N]
                            each hole through the free rung of tactics, alone, as the plan
                            research/hole-replay-plan.md set: writes research/hole-replay.*
  holes fill [--model haiku] [--workers N] [--limit N]
                            the holes the replay left open, each given to a model with no tools,
                            4 tries with Lean's errors between: writes research/hole-fill-<model>.*
  holes restated [--model haiku] [--workers N]
                            after a fill: failed tries that restate their hole's own `have`,
                            checked again with `exact <name>` after them, reported apart
  monitor [--cycles DIR]... [--out FILE]
                            count, across every cycle folder, what each open question of
                            research/proof-search-plan.md needs: writes research/proof-search-monitor.*
  lean escapes              no sorry, axiom, native_decide, ... in the Lean library or lean-mathlib/
  workspace [--print]       open the Mosaic workspace's pages in the browser
  site [--out DIR] [--base-url URL] [--check]
                            build the public site into site/ (static HTML; see docs/site.md);
                            --check builds into a scratch folder and fails on a broken link
  privacy-scan [--staged|--all]
                            refuse to publish private details (see semagram/privacy.py)
  hooks install             install the pre-commit privacy hook
"""

from __future__ import annotations

import contextlib
import json
import math
import re
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

from . import news, progress, sgm, tree

REPO = Path(__file__).resolve().parent.parent
SEMAGRAMS = REPO / "semagrams"


def _flag(args: list[str], name: str, default: str | None = None) -> str | None:
    if name in args:
        i = args.index(name)
        if i + 1 < len(args):
            value = args[i + 1]
            del args[i : i + 2]
            return value
    return default


def cmd_check(args: list[str]) -> int:
    sgs, problems = sgm.load_dir(SEMAGRAMS)
    trees, tree_problems = tree.load_all()
    problems = [*problems, *progress.problems_in_plan(), *news.problems(), *tree_problems]
    for p in problems:
        print(p)
    print(f"{len(sgs)} semagrams, {len(trees)} proof trees, {len(problems)} problems")
    return 1 if problems else 0


def _find(sid: str) -> sgm.Semagram:
    path = SEMAGRAMS / f"{sid}.sgm"
    if not path.exists():
        path = Path(sid)
    return sgm.load(path)


def cmd_render(args: list[str]) -> int:
    s = _find(args[0])
    print(sgm.dump(s) if "--sgm" in args else sgm.to_mermaid(s))
    return 0


GALLERY_HEAD = """# The semagram gallery

Generated by `python -m semagram gallery` from the `.sgm` files in this folder; do not edit by
hand. Each diagram is drawn from the same text an LLM reads. See
[docs/semagram-format.md](../docs/semagram-format.md) for the format.
"""


def gallery_text() -> str:
    sgs, _ = sgm.load_dir(SEMAGRAMS)
    order = {s: i for i, s in enumerate(sgm.STATUSES)}
    sgs.sort(key=lambda s: (-order.get(s.status, 0), s.id))
    out = [GALLERY_HEAD]
    for s in sgs:
        out.append(f"## {s.title}\n")
        meta = f"`{s.id}` · **{s.status}**"
        if s.headers.get("level"):
            meta += f" · {s.headers['level']}"
        if s.fields:
            meta += f" · {', '.join(s.fields)}"
        if s.tags:
            meta += " · " + " ".join(f"#{t}" for t in s.tags)
        out.append(meta + "\n")
        out.append(f"> {s.headers.get('claim', '')}\n")
        if s.statement:
            out.append("In Lean, as proved:\n\n```lean\n" + s.statement + "\n```\n")
        if s.checks:
            out.append("Tied to the claim by: " + ", ".join(f"`{c.name}`" for c in s.checks) + "\n")
        out.append("```mermaid\n" + sgm.to_mermaid(s) + "\n```\n")
        if s.steps:
            out.append("\n".join(f"{i}. {st.text}" for i, st in enumerate(s.steps, 1)) + "\n")
        if s.lean:
            out.append("Lean: " + ", ".join(f"`{n}`" for n in s.lean) + "\n")
        if s.matches:
            out.append(
                "Matches: " + ", ".join(f"[{m.target}](#{m.target}) ({m.relation})" for m in s.matches) + "\n"
            )
        out.append(f"Source: [{s.id}.sgm]({s.id}.sgm)\n")
    return "\n".join(out)


def cmd_gallery(args: list[str]) -> int:
    text = gallery_text()
    target = SEMAGRAMS / "README.md"
    if "--check" in args:
        current = target.read_text(encoding="utf-8") if target.exists() else ""
        if current != text:
            print("semagrams/README.md is out of date; run `python -m semagram gallery`")
            return 1
        return 0
    target.write_text(text, encoding="utf-8", newline="\n")
    print(f"wrote {target.relative_to(REPO).as_posix()}")
    return 0


def cmd_match(args: list[str]) -> int:
    sgs, _ = sgm.load_dir(SEMAGRAMS)
    me = next((s for s in sgs if s.id == args[0]), None)
    if me is None:
        print(f"no semagram `{args[0]}`")
        return 1
    ranked = sorted(((sgm.shape_overlap(me, s), s) for s in sgs if s.id != me.id), key=lambda t: -t[0])
    for score, s in ranked:
        print(f"{score:.2f}  {s.id:28} {s.headers.get('level', ''):7} {s.title}")
    return 0


def cmd_guess(args: list[str]) -> int:
    from .tools import sequences

    offset = int(_flag(args, "--offset", "0") or 0)
    seq = [Fraction(a) for a in args]
    fit = sequences.guess(seq, offset=offset)
    if fit is None:
        print("no polynomial fits with at least two terms to spare; give more terms")
        return 1
    print(
        f"a(n) = {fit}   (degree {fit.degree}, n from {offset}, "
        f"{fit.confirmed} term(s) beyond the minimum confirm it)"
    )
    return 0


def cmd_grid(args: list[str]) -> int:
    sub, rest = (args[0], args[1:]) if args else ("", [])
    if sub == "key":
        from . import oeis
        from .grid import key

        corpus = Path(_flag(rest, "--corpus") or oeis.corpus())
        if not (corpus / ".git").exists() and not (corpus / "seq").is_dir():
            print(f"no OEIS data at {corpus}: run `python -m semagram oeis` for how to fetch it")
            return 1
        head = subprocess.run(
            ["git", "-C", str(corpus), "rev-parse", "--short", "HEAD"], capture_output=True, text=True
        ).stdout.strip()
        source = f"oeis/oeisdata at {head}" if head else "the OEIS data"
        if "--g1" in rest:
            written = key.write(oeis.load(corpus, only_conjectures=False), source, "g1")
            count = len(written["items"])
            print(f"grid key: {count} known formulas drawn for G1 -> {key.path('g1')}")
            return 0
        written = key.write(oeis.load(corpus), source)
        count = len(written["items"])
        print(f"grid key: {count} conjectures that hold on every known term -> research/grid-key.json")
        return 0
    if sub not in ("scan", "trial"):
        print("usage: python -m semagram grid scan <numbers...> | grid key | grid trial")
        return 2
    try:
        from .grid import bank, scan, trial
    except ModuleNotFoundError as e:
        if e.name != "numpy":
            raise
        print('The grid needs numpy. Run once: pip install "semagram[grid]" (or: pip install numpy)')
        return 1
    if sub == "trial":
        from .grid import key, report

        keys = (_flag(rest, "--key", "g1") or "g1").split(",")  # g1,g0 runs both on one bank
        if any(which not in trial.TESTS for which in keys):
            print(f"--key is one or more of: {', '.join(trial.TESTS)}")
            return 2
        depth = int(_flag(rest, "--depth", str(trial.BARS["nodes"])) or 0)
        test_keys = [key.read(which) for which in keys]
        built = bank.build(depth, report=print)
        for which, test_key in zip(keys, test_keys, strict=True):
            results = trial.run(test_key, built, report=print)
            name = trial.TESTS[which]
            report.write(results, name)
            s = results["scrambled"]
            print(
                f"grid trial: {results['found']} of {results['key']['counted']} found "
                f"({results['recall']}%), "
                f"{s['strong']} strong hits on {s['copies']} scrambled copies; bars: "
                f"{trial.verdict(results)} -> research/{name}.md"
            )
        return 0
    offset = int(_flag(rest, "--offset", "0") or 0)
    depth = int(_flag(rest, "--depth", "6") or 0)
    names = _flag(rest, "--nodes")
    terms = {offset + i: int(v) for i, v in enumerate(rest)}
    if len(terms) < bank.SHORTEST:
        print(f"give at least {bank.SHORTEST} terms; a pattern on fewer is not evidence")
        return 1
    found = scan.scan(terms, bank.build(depth, names.split(",") if names else None))
    lines = scan.digest(found, max(terms))
    for line in lines:
        print(line)
    if not lines:
        print(
            f"no pattern saves {found.margin:.0f} bits beyond its own length "
            f"({len(found.hits)} weaker hit(s))"
        )
    return 0


def cmd_monitor(args: list[str]) -> int:
    from . import monitor, swarm

    roots = [Path(args[i + 1]) for i, a in enumerate(args[:-1]) if a == "--cycles"] or [swarm.CYCLES_DIR]
    if "--cycles" in args[-1:] or "--out" in args[-1:]:
        print("usage: python -m semagram monitor [--cycles DIR]... [--out FILE]")
        return 2
    data = monitor.watch(roots)
    out = monitor.write(data, Path(o) if (o := _flag(args, "--out")) else None)
    t = data["summary"]["totals"]
    print(
        f"monitor: {len(data['cycles'])} cycles; {t['tries']} Lean tries, {t['skeletons']} skeletons, "
        f"{t['from_drafts']} proofs from drafts, {t['pool_used']} that use the pool"
    )
    print(f"wrote {out}")
    return 0


def cmd_holes(args: list[str]) -> int:
    from . import holes, paths

    if args[:1] == ["list"]:
        total = 0
        for path, mathlib in holes.library_files():
            found = holes.find_holes(holes.plain_header(path.read_text(encoding="utf-8"), mathlib=mathlib))
            total += len(found)
            trivial = sum(1 for h in found if h.trivial)
            print(f"{path.relative_to(paths.root()).as_posix()}: {len(found)} holes, {trivial} trivial")
        print(f"{total} holes")
        return 0
    if args[:1] == ["fill"]:
        from . import holefill

        model = args[args.index("--model") + 1] if "--model" in args else "haiku"
        workers = int(args[args.index("--workers") + 1]) if "--workers" in args else 4
        limit = int(args[args.index("--limit") + 1]) if "--limit" in args else 0
        data = holefill.run(model=model, workers=workers, limit=limit)
        out = holefill.write_report(data)
        s = data["summary"]
        print(
            f"holes fill ({model}): {s['closed']} of {s['holes']} closed ({s['share']:.1%}): "
            + holefill.verdict(s["share"])
        )
        print(f"wrote {out}")
        return 0
    if args[:1] == ["restated"]:
        from . import holefill

        model = args[args.index("--model") + 1] if "--model" in args else "haiku"
        workers = int(args[args.index("--workers") + 1]) if "--workers" in args else 4
        data = holefill.recheck_restated(model=model, workers=workers)
        print(f"wrote {holefill.write_report(data)}")
        return 0
    if args[:1] == ["replay"]:
        workers = int(args[args.index("--workers") + 1]) if "--workers" in args else 4
        data = holes.replay(workers=workers)
        out = holes.write_report(data)
        s = data["summary"]
        print(
            f"holes replay: {s['closed']} of {s['counted']} closed ({s['share']:.1%}): "
            + holes.verdict(s["share"])
        )
        print(f"wrote {out}")
        return 0
    print("usage: python -m semagram holes list | holes replay [--workers N] | holes fill [--model M]")
    return 2


def cmd_lean(args: list[str]) -> int:
    from . import lean

    sub, rest = args[0], args[1:]
    if sub == "build":
        ok = True
        for project in (lean.LEAN_PROJECT, lean.MATHLIB_PROJECT):
            if project == lean.MATHLIB_PROJECT and not (project / ".lake" / "packages" / "mathlib").is_dir():
                print("lean-mathlib/ skipped: run `lake exe cache get` there first, to fetch Mathlib's build")
                continue
            r = lean.build(project=project)
            for m in r.messages:
                print(m.text)
            ok = ok and r.ok
        return 0 if ok else 1
    if sub == "check":
        project = lean.MATHLIB_PROJECT if "--mathlib" in rest else lean.LEAN_PROJECT
        rest = [a for a in rest if a != "--mathlib"]
        code = sys.stdin.read() if rest[0] == "-" else Path(rest[0]).read_text(encoding="utf-8")
        r = lean.check(code, project=project)
        print(json.dumps(r.to_json(), indent=1))
        return 0 if r.ok else 1
    if sub == "escapes":
        bad = 0
        # The Mathlib side package (lean-mathlib/) is held to the library's rules.
        folders = (lean.LEAN_PROJECT / "Semagram", lean.MATHLIB_PROJECT / lean.MATHLIB_LIBRARY)
        for p in sorted(p for f in folders for p in f.rglob("*.lean")):
            found = lean.find_escapes(p.read_text(encoding="utf-8"))
            if found:
                print(f"{p.relative_to(REPO).as_posix()}: {', '.join(found)}")
                bad += 1
        print("no trust escapes in the library" if not bad else f"{bad} file(s) with trust escapes")
        return 1 if bad else 0
    if sub == "verify":
        results = [lean.verify(n) for n in rest]
        print(json.dumps([r.to_json() for r in results], indent=1))
        return 0 if all(r.verified for r in results) else 1
    print(f"unknown: lean {sub}")
    return 2


def cmd_verify_all(args: list[str]) -> int:
    from . import lean

    sgs, problems = sgm.load_dir(SEMAGRAMS)
    if problems:
        for p in problems:
            print(p)
        return 1
    bad = 0
    for s in sgs:
        if s.status not in ("proved", "explained"):
            continue
        # 1. Each proof and each supporting name rests on the standard axioms only.
        for name in s.lean + s.uses:
            r = lean.verify(name)
            why = (
                "" if r.verified else " not found" if not r.found else f" axioms: {', '.join(r.nonstandard)}"
            )
            print(f"{'ok ' if r.verified else 'BAD'} {s.id:24} axioms     {name}{why}")
            bad += 0 if r.verified else 1
        # 2. Each proof proves exactly the pinned statement, and the checks tie it to the claim.
        for item in lean.fidelity(s.statement, s.lean, [(c.name, c.expr) for c in s.checks]):
            why = "" if item.ok else f"  -- {item.detail.splitlines()[0] if item.detail else 'failed'}"
            print(f"{'ok ' if item.ok else 'BAD'} {s.id:24} {item.kind:10} {item.name}{why}")
            bad += 0 if item.ok else 1
    # 3. Every node of a proof tree that names a proof: the same two checks.
    trees, tree_problems = tree.load_all()
    for p in tree_problems:
        print(p)
    bad += len(tree_problems)
    for t in trees:
        for n in t.nodes.values():
            if not n.lean:
                continue
            r = lean.verify(n.lean)
            why = (
                "" if r.verified else " not found" if not r.found else f" axioms: {', '.join(r.nonstandard)}"
            )
            print(f"{'ok ' if r.verified else 'BAD'} {t.id:24} axioms     {n.id}: {n.lean}{why}")
            bad += 0 if r.verified else 1
            if n.statement:
                for item in lean.fidelity(n.statement, [n.lean], []):
                    why = (
                        "" if item.ok else f"  -- {item.detail.splitlines()[0] if item.detail else 'failed'}"
                    )
                    print(f"{'ok ' if item.ok else 'BAD'} {t.id:24} statement  {n.id}: {n.lean}{why}")
                    bad += 0 if item.ok else 1
    print("all proved semagrams and tree nodes verified" if not bad else f"{bad} check(s) failed")
    return 1 if bad else 0


def cmd_swarm(args: list[str]) -> int:
    from . import swarm

    sub, rest = args[0], args[1:]
    if sub == "plan":
        note = _flag(rest, "--note", "") or ""
        model = _flag(rest, "--model", swarm.DEFAULT_MODEL) or swarm.DEFAULT_MODEL
        d = swarm.plan(rest[0], rest[1], note=note, model=model)
        print(d.relative_to(REPO).as_posix())
        return 0
    if sub == "run":
        parallel = int(_flag(rest, "--parallel", "3") or 3)
        d = Path(rest[0])
        results = swarm.run(d if d.is_absolute() else REPO / d, parallel=parallel)
        print(
            (d / "report.md").read_text(encoding="utf-8")
            if d.is_absolute()
            else (REPO / d / "report.md").read_text(encoding="utf-8")
        )
        return 0 if all(r["status"] == "ok" for r in results) else 1
    print(f"unknown: swarm {sub}")
    return 2


CYCLE_USAGE = (
    "usage: python -m semagram cycle <target> [--budget USD] [--timeout SECONDS] [--lenses a,b] "
    "[--strategies a,b] [--model M] [--repairs N] [--parallel N] [--note TEXT] [--second-proof TEXT] "
    "[--sketch-rounds N] [--sketchers N] [--early N] [--sketch-share F] [--escalate] [--dry-run]\n"
    "       python -m semagram cycle --resume <cycle-dir> [--budget USD] [--timeout SECONDS] "
    "[--second-proof TEXT] [--dry-run]\n"
    "A target that names an OEIS entry proved elsewhere starts only with --second-proof TEXT, which says "
    "what the earlier proof is and how it works."
)
FREE_TEXT = ("--note", "--second-proof")  # values that may start with dashes
# The sketch stage's settings (S8): `--sketch-rounds 0` runs a cycle without it, as before.
SKETCH_FLAGS = {
    "--sketch-rounds": ("sketch_rounds", int),
    "--sketchers": ("sketchers", int),
    "--early": ("early_checks", int),
    "--sketch-share": ("sketch_share", float),
}


def _settled_refusal(target: str, again: str) -> str:
    """Why `cycle` will not run on `target`: each OEIS entry it names that is proved elsewhere, or "".

    `again` is the command to run instead, with `--second-proof`.
    """
    from . import oeis

    named = oeis.a_numbers(target)
    found = oeis.settled_mentions(target, _settled_elsewhere(named)) if named else []
    proved = [m for m in found if m["how"] == "proved"]
    if not proved:
        return ""
    return "\n".join(
        [
            *[f"{m['a']} is proved {oeis.by_source(m['by'])} ({m['about']})." for m in proved],
            "A cycle on it would spend on a settled problem, so nothing was run. To aim for a second proof "
            "that a person can follow, say what the earlier proof is and how it works:",
            f'  {again} --second-proof "<the earlier proof, and how it works>"',
        ]
    )


def cmd_cycle(args: list[str]) -> int:
    from . import cycle

    takes_value = (
        "--budget",
        "--timeout",
        "--resume",
        "--lenses",
        "--strategies",
        "--model",
        "--repairs",
        "--parallel",
        *SKETCH_FLAGS,
        *FREE_TEXT,
    )
    values: dict[str, str] = {}
    rest: list[str] = []
    switches: set[str] = set()
    i = 0
    while i < len(args):
        a = args[i]
        if a in takes_value:
            # A note or an earlier proof is free text and may start with dashes; any other value may not.
            if i + 1 >= len(args) or (a not in FREE_TEXT and args[i + 1].startswith("--")):
                print(f"{a} needs a value\n{CYCLE_USAGE}")
                return 2
            values[a], i = args[i + 1], i + 2
            continue
        if a in ("--escalate", "--dry-run"):
            switches.add(a)
        elif a.startswith("--"):
            print(f"unknown option {a}\n{CYCLE_USAGE}")
            return 2
        else:
            rest.append(a)
        i += 1
    try:
        budget = float(values["--budget"]) if "--budget" in values else None
        timeout = float(values["--timeout"]) if "--timeout" in values else None
        repairs = int(values.get("--repairs", "1"))
        parallel = int(values.get("--parallel", "4"))
        sketching = {
            attr: kind(values[flag]) for flag, (attr, kind) in SKETCH_FLAGS.items() if flag in values
        }
    except ValueError as e:
        print(f"{e}\n{CYCLE_USAGE}")
        return 2
    if budget is not None and not (math.isfinite(budget) and budget >= 0):
        print(f"--budget must be a number of dollars, 0 or more (0: no limit)\n{CYCLE_USAGE}")
        return 2
    if timeout is not None and not (math.isfinite(timeout) and timeout > 0):
        print(f"--timeout must be a number of seconds, more than 0\n{CYCLE_USAGE}")
        return 2
    if any(v < 0 for v in sketching.values()) or sketching.get("sketch_share", 0) > 1:
        print(
            "--sketch-rounds, --sketchers and --early must be 0 or more, --sketch-share 0 to 1\n"
            + CYCLE_USAGE
        )
        return 2
    if repairs < 0 or parallel < 1:
        print(f"--repairs must be 0 or more, and --parallel 1 or more\n{CYCLE_USAGE}")
        return 2
    second = values.get("--second-proof")
    if second is not None and not second.strip():
        print(f"--second-proof needs the earlier proof: what it is and how it works\n{CYCLE_USAGE}")
        return 2
    dry = "--dry-run" in switches
    if "--resume" in values:
        allowed = {"--resume", "--budget", "--timeout", "--second-proof"}
        extra = sorted(set(values) - allowed) + sorted(switches - {"--dry-run"}) + rest
        if extra:
            print(
                f"--resume takes only --budget, --timeout, --second-proof and --dry-run, not {extra[0]}\n"
                + CYCLE_USAGE
            )
            return 2
        d = Path(values["--resume"])
        if not d.is_absolute():  # from where it was typed, or else from the repository
            d = d.resolve() if (d / "cycle.json").exists() else REPO / d
        if not (d / "cycle.json").exists():
            print(f"{d}: not a cycle folder (no cycle.json)")
            return 2
        plan = json.loads((d / "cycle.json").read_text(encoding="utf-8"))
        again = f"python -m semagram cycle --resume {values['--resume']}"
        if not (second or plan["options"].get("second_proof")) and (
            why := _settled_refusal(plan["target"], again)
        ):
            print(why)
            return 2
        if dry:
            print(cycle.describe_resume(d, budget, timeout, second))
            return 0
        summary = cycle.resume(d, budget_usd=budget, timeout_s=timeout, second_proof=second)
    else:
        if len(rest) != 1:
            print(CYCLE_USAGE)
            return 2
        if not second and (why := _settled_refusal(rest[0], f'python -m semagram cycle "{rest[0]}"')):
            print(why)
            return 2
        opts = cycle.Options(
            repairs=repairs, parallel=parallel, escalate="--escalate" in switches, **sketching
        )
        for flag, attr in (("--lenses", "lenses"), ("--strategies", "strategies")):
            if flag in values:
                setattr(opts, attr, [x.strip() for x in values[flag].split(",") if x.strip()])
        opts.model = values.get("--model", opts.model)
        opts.budget_usd = budget or 0.0
        opts.timeout_s = timeout or opts.timeout_s
        opts.note = values.get("--note", "")
        opts.second_proof = second or ""
        if dry:
            print(cycle.describe(rest[0], opts))
            return 0
        d = cycle.start(rest[0], opts)
        print(f"{d.relative_to(REPO).as_posix()}: running; Ctrl+C stops it, --resume carries on", flush=True)
        summary = cycle.drive(d)
    print((d / "report.md").read_text(encoding="utf-8"))
    return 0 if summary["outcome"] == "proved" else 1


def cmd_lean_tool(args: list[str]) -> int:
    from . import leantool

    d, job = _flag(args, "--cycle"), _flag(args, "--job")
    if not d or not job or args:
        print("usage: python -m semagram lean-tool --cycle <cycle-dir> --job <job-id>", file=sys.stderr)
        return 2
    return leantool.serve(Path(d), job)


def cmd_atlas(args: list[str]) -> int:
    from . import atlas, paths

    corpus = (
        Path(args[args.index("--corpus") + 1])
        if "--corpus" in args
        else paths.state() / "corpus" / "mathlib4"
    )
    mathlib = corpus / "Mathlib"
    if not mathlib.is_dir():
        print(f"no Mathlib source at {mathlib}: clone it with")
        print("  git clone --depth 1 https://github.com/leanprover-community/mathlib4.git " + str(corpus))
        return 1
    a = atlas.write(mathlib)
    print(
        f"atlas: {a['theorems']:,} theorems in {len(a['fields'])} fields -> atlas/README.md, atlas/atlas.json"
    )
    return 0


def cmd_oeis(args: list[str]) -> int:
    from . import oeis

    corpus = Path(args[args.index("--corpus") + 1]) if "--corpus" in args else oeis.corpus()
    if not (corpus / ".git").exists() and not (corpus / "seq").is_dir():
        print(f"no OEIS data at {corpus}: clone it (about 350 MB, no checkout needed) with")
        print(f"  git clone --depth 1 --no-checkout {oeis.MIRROR} {corpus}")
        return 1
    head = subprocess.run(
        ["git", "-C", str(corpus), "rev-parse", "--short", "HEAD"], capture_output=True, text=True
    ).stdout.strip()
    from . import agents

    sources = _settled_elsewhere()
    s = oeis.write(
        oeis.load(corpus), f"oeis/oeisdata at {head}" if head else "the OEIS data", sources=sources
    )
    print(
        f"oeis: {s['conjectures']:,} conjectures in {s['entries']:,} entries; {s['tested']:,} tested, "
        f"{s['refuted']:,} disagree with a term -> research/oeis-conjectures.md"
    )
    for e in s["elsewhere"]:
        print(
            f"oeis: {e['proved']:,} in entries {e['name']} proved, listed last; "
            f"{e['refuted']:,} in entries it refuted, marked"
        )
    if oeis.LEFTTOSOLVE not in sources:
        print(
            f"oeis: no lefttosolve proofs at {agents.corpus()}, so only {oeis.SETTLED_LIST.as_posix()} counts"
        )
    return 0


def _settled_elsewhere(only: list[str] | None = None) -> dict[str, dict]:
    """Every source that settles OEIS entries elsewhere (see `oeis.settled_lists`): lefttosolve.com's
    proofs when its corpus is here, then the list in research/settled-elsewhere.json.

    `only` looks up just those A-numbers in the corpus, which takes a moment; reading every proof
    file takes about half a minute.
    """
    from . import agents, oeis

    sources = {}
    folder = agents.corpus()
    if (folder / "proofs").is_dir():
        if only is None:
            entries = agents.settled_oeis_in(folder)
        else:
            entries = {a: how for a in only if (how := agents.settled_oeis_entry(folder, a))}
        sources[oeis.LEFTTOSOLVE] = {"about": agents.describe(folder), "entries": entries}
    return {**sources, **oeis.settled_lists()}


def cmd_agents(args: list[str]) -> int:
    from . import agents, conjectures, paths

    corpus = Path(args[args.index("--corpus") + 1]) if "--corpus" in args else agents.corpus()
    mathlib = paths.state() / "corpus" / "mathlib4" / "Mathlib"
    if not (corpus / "proofs").is_dir():
        print(f"no proofs at {corpus}: fetch them (about 2.4 GB) with")
        print(f"  git clone --depth 1 --filter=blob:none --no-checkout {agents.REPO} {corpus}")
        print(f"  git -C {corpus} sparse-checkout set --no-cone 'proofs/*' && git -C {corpus} checkout HEAD")
        return 1
    if not mathlib.is_dir():
        print(f"no Mathlib source at {mathlib}: run `python -m semagram atlas` first")
        return 1
    source = f"{agents.describe(corpus)}, against {agents.describe(mathlib.parent, 'Mathlib')}"
    statements = conjectures.corpus()
    subjects = None
    if (statements / "FormalConjectures").is_dir():  # to group the proofs by subject
        subjects = {s["name"]: s["ams"] for s in conjectures.read_all(statements)}
        source += f", with subjects from {agents.describe(statements, 'google-deepmind/formal-conjectures')}"
    r = agents.write(corpus, mathlib, source, subjects)
    print(
        f"agents: {r['files']:,} proof files, {r['ai']['theorems']:,} theorems; automation "
        f"{r['automation_share']['ai']}% vs Mathlib {r['automation_share']['mathlib']}% -> atlas/agents.md"
    )
    return 0


def cmd_metamath(args: list[str]) -> int:
    from . import agents, metamath

    corpus = Path(args[args.index("--corpus") + 1]) if "--corpus" in args else metamath.corpus()
    mm = corpus / "set.mm"
    if not mm.is_file():
        print(f"no set.mm at {corpus}: fetch it (about 50 MB) with")
        print(f"  git clone --depth 1 --filter=blob:none --no-checkout {metamath.REPO} {corpus}")
        print(f"  git -C {corpus} sparse-checkout set --no-cone /set.mm && git -C {corpus} checkout")
        return 1
    r = metamath.write(mm, agents.describe(corpus, "metamath/set.mm"))
    print(
        f"metamath: {r['theorems']:,} theorems in {len(r['fields'])} fields, {r['uses']:,} uses; "
        f"choice reaches {r['reach']['choice']}% -> atlas/metamath.md"
    )
    return 0


def cmd_prose(args: list[str]) -> int:
    from . import prose

    folder = Path(args[0]) if args else prose.corpus()
    if not (folder / "naturalproofs_proofwiki.json").is_file():
        print(f"no NaturalProofs data in {folder}; see semagram/prose.py for the source")
        return 1
    r = prose.write(folder)
    m = r["against"].get("methods_mathlib", {}).get("spearman")
    print(
        f"prose: {r['theorems']:,} theorems, {r['proofs']:,} proofs; methods against Mathlib {m} "
        "-> atlas/prose.md"
    )
    return 0


def cmd_provers(args: list[str]) -> int:
    from . import provers

    r = provers.write(Path(args[0]) if args else None)
    if not r["systems"]:
        print("no Rocq or HOL Light sources under .semagram/corpus; see semagram/provers.py")
        return 1
    print("provers: " + "; ".join(f"{s['system']} {s['all']['theorems']:,} theorems" for s in r["systems"]))
    return 0


def cmd_isabelle(args: list[str]) -> int:
    from . import isabelle

    folder = Path(args[0]) if args else isabelle.corpus()
    if not (folder / "src" / "HOL").is_dir():
        print(f"no Isabelle sources at {folder}; see semagram/isabelle.py")
        return 1
    r = isabelle.write(folder)
    h = r["h12"]
    print(
        f"isabelle: {r['theorems']:,} theorems in {r['sessions']} sessions; H12 {h['verdict']} "
        f"({h['within']} of {h['fields']} fields within the gap) -> atlas/isabelle.md"
    )
    return 0


def cmd_history(args: list[str]) -> int:
    from . import history

    r = history.write(Path(args[0]) if args else None)
    if not r["releases"]:
        print("no Mathlib releases under .semagram/corpus/mathlib-history; see semagram/history.py")
        return 1
    h = r["h13"]
    print(
        f"history: {len(r['releases'])} releases; automation "
        f"{' -> '.join(f'{a}%' for a in h['automation'])}; H13 {h['verdict']} -> atlas/history.md"
    )
    return 0


def cmd_projects(args: list[str]) -> int:
    from . import projects

    r = projects.write(Path(args[0]) if args else None)
    if not r["projects"]:
        print("no projects under .semagram/corpus/lean-projects; see semagram/projects.py")
        return 1
    h = r["h11"]
    print(
        f"projects: {len(r['projects'])} rows, {r['theorems']:,} theorems; H11 {h['verdict']} "
        f"({h['within']} of {h['projects']} within the gap) -> atlas/projects.md"
    )
    return 0


def cmd_retro(args: list[str]) -> int:
    from . import retro

    r = retro.write(Path(args[0]) if args else None)
    if not r["trees"]:
        print("no projects under .semagram/corpus/lean-projects; see semagram/projects.py")
        return 1
    print(
        f"retro: {len(r['trees'])} trees; H14 {r['h14']['verdict']}, H15 {r['h15']['verdict']} "
        "-> atlas/retro/README.md"
    )
    return 0


def cmd_news(args: list[str]) -> int:
    from . import paths

    target = paths.root() / "NEWS.md"
    if "--check" in args:
        current = target.read_text(encoding="utf-8") if target.exists() else ""
        if current != news.markdown(news.load()):
            print("NEWS.md is out of date; run `python -m semagram news`")
            return 1
        return 0
    news.write()
    print(f"news: {len(news.load())} items -> NEWS.md")
    return 0


def cmd_libraries(args: list[str]) -> int:
    from . import libraries

    r = libraries.write()
    pairs = [p for p in r["automation"]["pairs"] if p["spearman"] is not None]
    print(
        f"libraries: {len(r['digests'])} digests; automation compared in {len(pairs)} pairs of libraries "
        "-> atlas/libraries.md"
    )
    return 0


def cmd_afp(args: list[str]) -> int:
    from . import afp

    thys = Path(args[args.index("--corpus") + 1]) if "--corpus" in args else afp.corpus()
    meta = afp.metadata()
    if not thys.is_dir():
        print(f"no AFP release at {thys}: download {afp.SITE} (about 100 MB) and unpack it into")
        print(f"  {thys.parent.parent}; for the entries' topics, clone {afp.METADATA} into")
        print(f"  {meta.parent.parent} with only metadata/ checked out")
        return 1
    source = f"the AFP release {thys.parent.name}"
    if meta.is_dir():
        from . import agents

        source += f", topics from {agents.describe(meta.parent.parent, 'the AFP metadata')}"
    r = afp.write(thys, meta, source)
    a = r["all"]
    print(
        f"afp: {r['theorems']:,} theorems in {r['entries']:,} entries; automation {a['automation']}% "
        f"({a['automation_with_search']}% with search) -> atlas/afp.md"
    )
    return 0


def cmd_conjectures(args: list[str]) -> int:
    from . import agents, conjectures

    corpus = Path(args[args.index("--corpus") + 1]) if "--corpus" in args else conjectures.corpus()
    if not (corpus / "FormalConjectures").is_dir():
        print(f"no statements at {corpus}: fetch them (about 20 MB) with")
        print(f"  git clone --depth 1 {conjectures.REPO} {corpus}")
        return 1
    proofs = agents.corpus()
    source = agents.describe(corpus, "google-deepmind/formal-conjectures")
    if (proofs / "proofs").is_dir():
        source += f", against {agents.describe(proofs)}"
    r = conjectures.write(corpus, source, proofs if (proofs / "proofs").is_dir() else None)
    print(
        f"conjectures: {r['statements']:,} statements, {r['categories']['research open']:,} open; "
        f"{r['settled_there']['matched']:,} settled on lefttosolve -> atlas/conjectures.md"
    )
    return 0


def cmd_papers(args: list[str]) -> int:
    from . import papers

    set_spec = _flag(args, "--set", "math") or "math"
    since = _flag(args, "--since", "2024-12-01") or "2024-12-01"
    out = papers.folder(set_spec, since)
    if args[:1] == ["fetch"]:
        print(f"papers: {papers.harvest(set_spec, since):,} pages cached in {out}")
        return 0
    if not list(out.glob("page-*.xml.gz")):
        print(f"no arXiv pages at {out}: run `python -m semagram papers fetch` first")
        return 1
    done = (out / "next.txt").exists() and (out / "next.txt").read_text(encoding="utf-8").strip() == "done"
    source = f"arXiv `{set_spec}`, records changed since {since}" + ("" if done else ", harvest unfinished")
    p = papers.write(out, source)
    print(f"papers: {p['papers']:,} papers in {len(p['fields'])} fields -> atlas/papers.md")
    return 0


def cmd_serve(args: list[str]) -> int:
    from . import serve

    serve.serve(int(_flag(args, "--port", str(serve.DEFAULT_PORT)) or serve.DEFAULT_PORT))
    return 0


def cmd_workspace(args: list[str]) -> int:
    import webbrowser

    from . import workspace

    urls = workspace.urls()
    for u in urls:
        print(u)
    if "--print" not in args:
        for u in urls:
            webbrowser.open_new_tab(u)
    return 0


def cmd_privacy_scan(args: list[str]) -> int:
    from . import privacy

    staged = "--all" not in args
    paths = privacy.staged_files() if staged else privacy.tracked_files()
    hits = privacy.scan(paths, staged=staged)
    for h in hits:
        print(h)
    if hits:
        print(
            f"\n{len(hits)} possible private detail(s). Move them to private/ (git-ignored), or, "
            "if a hit is a false alarm, reword it. Nothing was committed."
        )
        return 1
    return 0


def cmd_hooks(args: list[str]) -> int:
    from . import privacy

    if args[:1] == ["install"]:
        print(f"installed {privacy.install_hook().relative_to(REPO).as_posix()}")
        return 0
    print("usage: hooks install")
    return 2


def cmd_window(args: list[str]) -> int:
    import shutil
    import subprocess

    app_dir = REPO / "app"
    exe = app_dir / "node_modules" / ".bin" / ("electron.cmd" if sys.platform == "win32" else "electron")
    if not exe.exists():
        print("The window is not installed. Run once:  npm install --prefix app")
        return 1
    npm = shutil.which("npm") or "npm"
    extra = ["--", *args] if args else []
    return subprocess.call([npm, "start", "--prefix", str(app_dir), *extra], shell=sys.platform == "win32")


def cmd_walkthroughs(args: list[str]) -> int:
    from . import walkthrough

    if args[:1] != ["check"]:
        print("usage: walkthroughs check")
        return 2
    problems = walkthrough.check_all()
    for p in problems:
        print(p)
    print(f"{len(walkthrough.files())} walkthroughs, {len(problems)} problems")
    return 1 if problems else 0


LINK_RE = re.compile(r"\[[^\]]*\]\(([^)\s]+)\)")
CODE_BLOCK_RE = re.compile(r"```.*?```", re.S)


def cmd_docs_check(args: list[str]) -> int:
    from . import privacy

    bad = 0
    for rel in privacy.tracked_files():
        if not rel.endswith(".md"):
            continue
        text = (REPO / rel).read_text(encoding="utf-8")
        text = CODE_BLOCK_RE.sub("", text)  # links inside code blocks are examples, not links
        for target in LINK_RE.findall(text):
            if target.startswith(("http://", "https://", "mailto:", "#")):
                continue
            path = target.split("#", 1)[0]
            if path and not (REPO / rel).parent.joinpath(path).exists():
                print(f"{rel}: broken link to {target}")
                bad += 1
    print("all relative links resolve" if not bad else f"{bad} broken link(s)")
    return 1 if bad else 0


def cmd_site(args: list[str]) -> int:
    import datetime
    import tempfile

    from . import paths, website

    repo_url = website.repo_url_from_git(paths.root())
    owner_repo = repo_url.removeprefix("https://github.com/").split("/")
    default_base = (
        f"https://{owner_repo[0].lower()}.github.io/{owner_repo[1]}/" if len(owner_repo) == 2 else "/"
    )
    base_url = _flag(args, "--base-url", default_base) or default_base
    out_flag = _flag(args, "--out")
    today = datetime.date.today().isoformat()

    def build_and_check(out: Path) -> int:
        try:
            written = website.build(out, base_url, repo_url, today)
        except sgm.ParseError as e:
            print(e)
            return 1
        problems = website.check_links(out)
        for problem in problems:
            print(problem)
        pages = sum(1 for f in written if f.suffix == ".html")
        print(
            f"{pages} pages, {len(written)} files" + (f", {len(problems)} broken link(s)" if problems else "")
        )
        return 1 if problems else 0

    if "--check" in args:
        with tempfile.TemporaryDirectory() as scratch:
            return build_and_check(Path(scratch) / "site")
    out = Path(out_flag) if out_flag else paths.root() / "site"
    code = build_and_check(out)
    print(f"wrote {out}")
    return code


COMMANDS = {
    "check": cmd_check,
    "render": cmd_render,
    "gallery": cmd_gallery,
    "match": cmd_match,
    "guess": cmd_guess,
    "grid": cmd_grid,
    "holes": cmd_holes,
    "monitor": cmd_monitor,
    "lean": cmd_lean,
    "verify-all": cmd_verify_all,
    "atlas": cmd_atlas,
    "oeis": cmd_oeis,
    "papers": cmd_papers,
    "agents": cmd_agents,
    "metamath": cmd_metamath,
    "conjectures": cmd_conjectures,
    "afp": cmd_afp,
    "libraries": cmd_libraries,
    "news": cmd_news,
    "prose": cmd_prose,
    "provers": cmd_provers,
    "projects": cmd_projects,
    "retro": cmd_retro,
    "isabelle": cmd_isabelle,
    "history": cmd_history,
    "swarm": cmd_swarm,
    "cycle": cmd_cycle,
    "lean-tool": cmd_lean_tool,
    "serve": cmd_serve,
    "workspace": cmd_workspace,
    "privacy-scan": cmd_privacy_scan,
    "hooks": cmd_hooks,
    "window": cmd_window,
    "walkthroughs": cmd_walkthroughs,
    "docs-check": cmd_docs_check,
    "site": cmd_site,
}


def main(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if not args or args[0] in ("-h", "--help", "help") or args[0] not in COMMANDS:
        print(__doc__)
        return 0 if not args or args[0] in ("-h", "--help", "help") else 2
    with contextlib.suppress(AttributeError, ValueError):  # not every stream can be reconfigured
        sys.stdout.reconfigure(encoding="utf-8")  # type: ignore[attr-defined]
    return COMMANDS[args[0]](args[1:])


if __name__ == "__main__":
    sys.exit(main())
