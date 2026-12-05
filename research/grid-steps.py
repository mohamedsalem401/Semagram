"""Experiments A to C of research/grid-steps-plan.md: trace each problem's definition, scan the trace.

Run from the repository root: `python research/grid-steps.py [programs folder]` (needs numpy). The
folder holds the blind programs (research/grid-steps/ by default): one `A<number>.py` per problem
in n, with `FIRST`, `a(n)` and `conjecture(n)`, and `ca.py` with `stage(rule, t)`. The tracer is the
one the plan fixed: for a problem in n, the final value of every integer local of the program's
functions in each call, how many times each changed, and each one minus n; for a cellular
automaton, five counts per stage. Every column of at least 12 values is scanned with a bank of up
to 7 nodes, and its strong lines are printed. Results go to research/grid-steps.json.
"""

import importlib.util
import json
import sys
import time
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from semagram.grid import bank, scan  # noqa: E402

FEWEST = 12  # values a column needs before it is scanned
LAST_N = 200  # the n traced, for a problem in n
STAGES = 63  # the stages traced, for a cellular automaton
SLOW = 0.2  # seconds: a call slower than this is traced at its returns only, not line by line
TOO_SLOW = 30.0  # seconds: a call slower than this ends the trace of that problem
IN_N = ("A084068", "A173644", "A245621", "A248982", "A249264", "A249265")
CA_RULES = {
    "A269815": 35,
    "A270088": 73,
    "A270287": 145,
    "A271005": 245,
    "A271061": 261,
    "A270222": 131,
    "A271286": 337,
}
C010 = (35, 43, 59)
C012 = (131, 163, 171, 227, 235, 771, 787, 803, 811, 819, 827, 835, 851, 867, 875, 883, 891)


def load(folder: Path, name: str):
    spec = importlib.util.spec_from_file_location(name, folder / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def _ints(frame) -> dict[str, int]:
    return {k: v for k, v in frame.f_locals.items() if isinstance(v, int) and not isinstance(v, bool)}


def traced_call(module, function, n: int, lines: bool) -> tuple[object, dict, Counter]:
    """Call function(n); return its result, the integer locals of the module's functions at their
    last return, and (when lines) how many times each changed during the call."""
    finals: dict[str, int] = {}
    changes: Counter = Counter()
    last: dict[str, int] = {}
    here = module.__file__

    def on_return(frame) -> None:
        for k, v in _ints(frame).items():
            finals[f"{frame.f_code.co_name}.{k}"] = v

    def local(frame, event, arg):
        if event == "line":
            for k, v in _ints(frame).items():
                key = f"{frame.f_code.co_name}.{k}"
                if last.get(key) != v:
                    changes[key] += 1
                    last[key] = v
        elif event == "return":
            on_return(frame)
        return local

    def tracer(frame, event, arg):
        return local if frame.f_code.co_filename == here else None

    def profiler(frame, event, arg):
        if event == "return" and frame.f_code.co_filename == here:
            on_return(frame)

    if lines:
        sys.settrace(tracer)
    else:
        sys.setprofile(profiler)
    try:
        result = function(n)
    finally:
        sys.settrace(None)
        sys.setprofile(None)
    return result, finals, changes


def trace_in_n(module) -> tuple[dict[str, dict[int, int]], list[str]]:
    """The trace's columns for a problem in n, and notes on what was cut short."""
    columns: dict[str, dict[int, int]] = {}
    outputs: dict[str, dict[int, int]] = {"a": {}, "lhs": {}, "rhs": {}}
    notes = []
    for fname in ("a", "conjecture"):
        function = getattr(module, fname)
        for n in range(module.FIRST, LAST_N + 1):
            began = time.perf_counter()
            function(n)
            took = time.perf_counter() - began
            result, finals, changes = traced_call(module, function, n, lines=took < SLOW)
            if fname == "a":
                outputs["a"][n] = result
            elif result is not None:
                outputs["lhs"][n], outputs["rhs"][n] = result
            for key, v in finals.items():
                columns.setdefault(f"{fname}: {key}", {})[n] = v
                columns.setdefault(f"{fname}: {key} - n", {})[n] = v - n
            for key, c in changes.items():
                columns.setdefault(f"{fname}: changes of {key}", {})[n] = c
            if took > TOO_SLOW:  # the next call would take longer still
                notes.append(f"{fname}: stopped after n = {n} ({took:.0f} s for one call)")
                break
    plain = [outputs["a"], outputs["lhs"], outputs["rhs"], {n: n for n in range(LAST_N + 1)}]
    return _keep(columns, plain), notes


def _run(values: dict[int, int]) -> dict[int, int]:
    """The longest run of consecutive n."""
    best, current = {}, {}
    for n in sorted(values):
        if current and n != max(current) + 1:
            current = {}
        current[n] = values[n]
        if len(current) > len(best):
            best = dict(current)
    return best


def _keep(columns: dict[str, dict[int, int]], plain: list[dict[int, int]]) -> dict[str, dict[int, int]]:
    """Drop short columns, the program's own outputs and n, and repeats of a column kept already."""
    kept: dict[str, dict[int, int]] = {}
    for name, values in columns.items():
        run = _run(values)
        if len(run) < FEWEST:
            continue
        if any(all(p.get(n) == v for n, v in run.items()) for p in plain if p):
            continue
        if any(other == run for other in kept.values()):
            continue
        kept[name] = run
    return kept


def trace_ca(stages: list[tuple[int, frozenset]]) -> dict[str, dict[int, int]]:
    """Five counts per stage: cells off the background, how many of them changed since the stage
    before and the one before that, how many lie on the axes, and the radius of the pattern."""
    off = [cells for _, cells in stages]
    columns = {
        "off the background": {t: len(off[t]) for t in range(STAGES + 1)},
        "changed since t - 1": {t: len(off[t] ^ off[t - 1]) for t in range(1, STAGES + 1)},
        "changed since t - 2": {t: len(off[t] ^ off[t - 2]) for t in range(2, STAGES + 1)},
        "on the axes": {t: sum(1 for x, y in off[t] if x == 0 or y == 0) for t in range(STAGES + 1)},
        "radius": {t: max((max(abs(x), abs(y)) for x, y in off[t]), default=0) for t in range(STAGES + 1)},
    }
    return columns


def digest(columns: dict[str, dict[int, int]], grid) -> dict[str, dict]:
    """Each column's strong lines, and how many bits its strongest group saves beyond its length."""
    out = {}
    for name, values in columns.items():
        found = scan.scan(values, grid)
        strong = found.strong(max(values))
        if strong:
            lines = scan.digest(found, max(values), limit=4)
            out[name] = {"lines": lines, "net": round(strong[0].net(), 1)}
    return out


def show(found: dict[str, dict]) -> None:
    for column, row in found.items():
        for line in row["lines"]:
            print(f"   [{column}] {line[:180]}")


def scan_with_leaves(target: dict[int, int], leaves: dict[str, dict[int, int]], depth: int):
    """Scan the target with a bank whose leaves also hold these columns, each at its own n (0
    where it has no value). The leaves stay registered until the scan has checked its hits."""
    from semagram.grid import nodes

    for name, values in leaves.items():
        nodes.NODES[name] = nodes.Node(
            name, 0, lambda count, v=values: [v.get(i, 0) for i in range(count)], reason="a traced column"
        )
    saved = nodes.DEFAULT
    nodes.DEFAULT = saved + tuple(leaves)
    try:
        return scan.scan(target, bank.build(depth))
    finally:
        nodes.DEFAULT = saved
        for name in leaves:
            del nodes.NODES[name]


def building_blocks(module, columns: dict[str, dict[int, int]], found: dict[str, dict]) -> dict:
    """Experiment B: the three strongest columns as leaves, and the target scanned again."""
    best = sorted(found, key=lambda c: -found[c]["net"])[:3]
    leaves = {f"c{i + 1}": columns[c] for i, c in enumerate(best)}
    if not leaves:
        return {"leaves": {}, "lines": []}
    target = {n: module.a(n) for n in range(module.FIRST, 41)}
    found_again = scan_with_leaves(target, leaves, 7)
    lines = scan.digest(found_again, max(target), limit=8)
    lines = [line for line in lines if any(k in line for k in leaves)]
    return {"leaves": {k: c for k, c in zip(leaves, best, strict=True)}, "lines": lines}


def collisions(limit: int = 600_000_000, chunk: int = 10_000_000) -> list[int]:
    """Experiment C1: the n up to limit where n(5n - 3)/2 is triangular, so 20n^2 - 12n + 1 is a square."""
    import numpy as np

    out = []
    for lo in range(1, limit, chunk):
        n = np.arange(lo, min(lo + chunk, limit), dtype=np.int64)
        v = 20 * n * n - 12 * n + 1
        r = np.sqrt(v.astype(np.float64)).astype(np.int64)
        for d in (-1, 0, 1):
            hit = (r + d) * (r + d) == v
            out.extend(int(x) for x in n[hit])
    return sorted(set(out))


def groups(keys: dict[int, object]) -> list[list[int]]:
    """The rules, grouped by equal keys."""
    out: dict[str, list[int]] = {}
    for rule, key in keys.items():
        out.setdefault(json.dumps(key, sort_keys=True), []).append(rule)
    return sorted(out.values())


def main() -> None:
    folder = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "research" / "grid-steps"
    grid = bank.build(7)
    results: dict[str, dict] = {}
    print("# A. The traced definition, problems in n")
    for name in IN_N:
        module = load(folder, name)
        began = time.perf_counter()
        columns, notes = trace_in_n(module)
        found = digest(columns, grid)
        took = time.perf_counter() - began
        print(f"== {name}: {len(columns)} columns, {len(found)} with a strong line ({took:.0f} s)")
        for note in notes:
            print(f"   ({note})")
        show(found)
        results[name] = {"columns": len(columns), "notes": notes, "digest": found}
        results[name]["blocks"] = building_blocks(module, columns, found)
    print("# A. The traced definition, cellular automata")
    ca = load(folder, "ca")
    rules = sorted(set(CA_RULES.values()) | set(C010) | set(C012))
    by_rule, pictures = {}, {}
    for rule in rules:
        stages = [ca.stage(rule, t) for t in range(STAGES + 1)]
        by_rule[rule] = digest(trace_ca(stages), grid)
        pictures[rule] = [[background, sorted(off)] for background, off in stages]
        if rule in CA_RULES.values():
            print(f"== {next(a for a, r in CA_RULES.items() if r == rule)} (Rule {rule})")
            show(by_rule[rule])
    for name, rule in CA_RULES.items():
        results[name] = {"rule": rule, "digest": by_rule[rule]}
    print("# B. Building blocks")
    for name in IN_N:
        b = results[name]["blocks"]
        print(f"== {name}: leaves {b['leaves']}")
        for line in b["lines"]:
            print(f"   {line[:200]}")
    print("# C. Where it breaks")
    found_n = collisions()
    print(f"C1: n with n(5n - 3)/2 triangular, up to 6e8: {found_n}")
    c1 = digest({"collisions": dict(enumerate(found_n, 1))}, grid) if len(found_n) >= bank.SHORTEST else {}
    show(c1)
    # Two rules' digests agree when every column states the same patterns, whatever bits they save.
    said = {
        r: {c: [line.split("  [")[0] for line in row["lines"]] for c, row in d.items()}
        for r, d in by_rule.items()
    }
    c2 = {
        "by digest": groups({r: said[r] for r in C010}),
        "by picture": groups({r: pictures[r] for r in C010}),
    }
    c3 = {
        "by digest": groups({r: said[r] for r in C012}),
        "by picture": groups({r: pictures[r] for r in C012}),
    }
    print(f"C2: Rules 35, 43, 59 by digest {c2['by digest']}; by picture {c2['by picture']}")
    print(f"C3: the 17 rules by digest {c3['by digest']}")
    print(f"    by picture {c3['by picture']}")
    results["C"] = {"collisions": found_n, "collisions digest": c1, "C010": c2, "C012": c3}
    results["by rule"] = {str(r): d for r, d in by_rule.items()}
    out = ROOT / "research" / "grid-steps.json"
    out.write_bytes((json.dumps(results, indent=1, ensure_ascii=False) + "\n").encode("utf-8"))
    print(f"-> {out.relative_to(ROOT).as_posix()}")


if __name__ == "__main__":
    main()
