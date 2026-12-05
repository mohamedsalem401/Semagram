"""Tool G of research/grid-proofs-plan.md: write the Lean proof of a picture law found by tool L or L2.

The file states the automaton from its rule number alone, the background in closed form, and the
law as a proposition in linear arithmetic with remainders. It proves that from stage t0 on every
cell is the background, flipped exactly where the law holds:

- outside the light cone |x| + |y| <= t every cell is the background;
- stage t0 is checked cell by cell inside the cone, by `decide`;
- one induction step proves the law at t + 1 from the law at t: it splits on the six cells
  involved and closes each case by `rfl`, `decide` or `omega`.

The file is core Lean, with no `sorry`, `native_decide` or other escape.

Run: python research/grid-proofs-lean.py RULE [laws.json]        (prints the Lean file)
     python research/grid-proofs-lean.py --check laws.json out.json [threads]
                                                 (writes and checks every law's file)
"""

from __future__ import annotations

import json
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
AX, AY = "(x.natAbs : Int)", "(y.natAbs : Int)"


def _capped(expr: str, v: int) -> str:
    c = v - 1  # tool L stores the capped value plus 1
    if c == -1:
        return f"{expr} ≤ -1"
    if c == 3:
        return f"3 ≤ {expr}"
    return f"{expr} = {c}"


def _capped_max(scale: int, v: int) -> str:
    """t - scale * max(|x|, |y|), capped at -1 and 3, equal to v - 1, written without `max`."""
    c, s = v - 1, ("" if scale == 1 else f"{scale} * ")
    a, b = f"{s}{AX}", f"{s}{AY}"
    if c == -1:
        return f"((t : Int) + 1 ≤ {a} ∨ (t : Int) + 1 ≤ {b})"
    if c == 3:
        return f"({a} ≤ (t : Int) - 3 ∧ {b} ≤ (t : Int) - 3)"
    return (
        f"({a} ≤ (t : Int) - {c} ∧ {b} ≤ (t : Int) - {c} ∧ ({a} = (t : Int) - {c} ∨ {b} = (t : Int) - {c}))"
    )


PLAIN = {
    "x mod 2": "x % 2",
    "y mod 2": "y % 2",
    "x + y mod 2": "(x + y) % 2",
    "x mod 4": "x % 4",
    "y mod 4": "y % 4",
    "x + y mod 4": "(x + y) % 4",
    "x - y mod 4": "(x - y) % 4",
    "|x| mod 4": f"{AX} % 4",
    "|y| mod 4": f"{AY} % 4",
    "|x| + |y| mod 4": f"({AX} + {AY}) % 4",
    "|x| - |y| mod 4": f"({AX} - {AY}) % 4",
    "t mod 2": "(t : Int) % 2",
    "t mod 4": "(t : Int) % 4",
}


def feature_prop(name: str, v: int) -> str:
    """The proposition `feature(t, x, y) = v`, in terms omega reads."""
    if name == "on an axis":
        return "(x = 0 ∨ y = 0)" if v else "(x ≠ 0 ∧ y ≠ 0)"
    if name == "on a diagonal":
        return "x.natAbs = y.natAbs" if v else "x.natAbs ≠ y.natAbs"
    if name in PLAIN:
        return f"{PLAIN[name]} = {v}"
    if name == "t - |x| - |y|":
        return _capped(f"(t : Int) - {AX} - {AY}", v)
    if name == "t - 2|x| - 2|y|":
        return _capped(f"(t : Int) - 2 * {AX} - 2 * {AY}", v)
    if name == "t - max(|x|, |y|)":
        return _capped_max(1, v)
    if name == "t - 2 max(|x|, |y|)":
        return _capped_max(2, v)
    return _l2_prop(name, v)


L2_QUANT = {
    "x": "x",
    "y": "y",
    "|x|": AX,
    "|y|": AY,
    "|x| + |y|": f"({AX} + {AY})",
    "|x| - |y|": f"({AX} - {AY})",
    "t": "(t : Int)",
}


def _wide(expr: str, v: int) -> str:
    c = v - 2  # L2 stores the value capped at -2 and 6, plus 2
    if c == -2:
        return f"{expr} ≤ -2"
    if c == 6:
        return f"6 ≤ {expr}"
    return f"{expr} = {c}"


def _wide_max(scale: int, v: int) -> str:
    c, s = v - 2, ("" if scale == 1 else f"{scale} * ")
    a, b = f"{s}{AX}", f"{s}{AY}"
    if c == -2:
        return f"((t : Int) + 2 ≤ {a} ∨ (t : Int) + 2 ≤ {b})"
    if c == 6:
        return f"({a} ≤ (t : Int) - 6 ∧ {b} ≤ (t : Int) - 6)"
    return (
        f"({a} ≤ (t : Int) - {c} ∧ {b} ≤ (t : Int) - {c} ∧ ({a} = (t : Int) - {c} ∨ {b} = (t : Int) - {c}))"
    )


def _l2_prop(name: str, v: int) -> str:
    """The features L2 adds (grid-proofs-ca2.py)."""
    for q, e in L2_QUANT.items():
        for m in (3, 6, 8):
            if name == f"{q} mod {m}":
                return f"{e} % {m} = {v}"
    if name == "t - |x| - |y| (wide)":
        return _wide(f"(t : Int) - {AX} - {AY}", v)
    if name == "t - 2|x| - 2|y| (wide)":
        return _wide(f"(t : Int) - 2 * {AX} - 2 * {AY}", v)
    if name == "t - max(|x|, |y|) (wide)":
        return _wide_max(1, v)
    if name == "t - 2 max(|x|, |y|) (wide)":
        return _wide_max(2, v)
    if name == "min(|x|, |y|)":
        if v < 3:
            return f"(({AX} = {v} ∧ {v} ≤ {AY}) ∨ ({AY} = {v} ∧ {v} ≤ {AX}))"
        return f"(3 ≤ {AX} ∧ 3 ≤ {AY})"
    raise KeyError(name)


def law_prop(law: dict) -> str:
    """The law as a disjunction with one conjunction per table entry that says 'differs'."""
    on = [k for k, v in law["table"].items() if v == 1]
    if not law["features"]:
        return "True" if on else "False"
    terms = [
        "("
        + " ∧ ".join(feature_prop(n, int(v)) for n, v in zip(law["features"], key.split(","), strict=True))
        + ")"
        for key in on
    ]
    return "\n    ∨ ".join(terms) if terms else "False"


HEARTBEATS = 20_000_000  # 50 times Lean's default, for the case split of a large law


def background(rule: int) -> str:
    b0, b9 = rule & 1, (rule >> 9) & 1
    if not b0:
        return "false"
    return "decide (0 < t)" if b9 else "decide (t % 2 = 1)"


SPLIT = """\
  by_cases h0 : {P} x y <;> by_cases h1 : {P} (x + 1) y <;> by_cases h2 : {P} (x - 1) y <;>
    by_cases h3 : {P} x (y + 1) <;> by_cases h4 : {P} x (y - 1) <;> by_cases h5 : {Q} x y <;>
    simp only [h0, h1, h2, h3, h4, h5, decide_true, decide_false, Bool.xor_false, Bool.xor_true,
      Bool.not_true, Bool.not_false, bit, hb, hb'] <;>
    first | rfl | decide | (exfalso; simp only [{unfold}] at * <;> omega)"""


def lean_file(rule: int, law: dict) -> str:
    t0, bg = law["t0"], background(rule)
    if bg.startswith("decide (0") and t0 == 0:
        t0 = 1  # the background is OFF at stage 0 only, so the step starts at 1, where the law also holds
    ns = f"Semagram.Auto.R{rule}"
    lines = [
        f"/-\nRule {rule}: the picture law tool L or L2 found (research/grid-proofs-ca*.py), proved by the file",
        f"research/grid-proofs-lean.py wrote, with no hand edit. From stage {t0} on, a cell differs from",
        "the background exactly where `law` holds.\n-/",
        f"namespace {ns}",
        "",
        "set_option linter.unusedSimpArgs false",
        "",
        "/-- A cell's value as a number: ON is 1, OFF is 0. -/",
        "def bit (b : Bool) : Nat := if b then 1 else 0",
        "",
        f"/-- Stage t of Rule {rule} from one ON cell: the next value is bit (own + 2 * ON neighbours) of {rule}. -/",
        "def cell : Nat → Int → Int → Bool",
        "  | 0, x, y => decide (x = 0 ∧ y = 0)",
        f"  | t + 1, x, y => Nat.testBit {rule} (bit (cell t x y)",
        "      + 2 * (bit (cell t (x + 1) y) + bit (cell t (x - 1) y) + bit (cell t x (y + 1)) + bit (cell t x (y - 1))))",
        "",
        f"theorem cell_succ (t : Nat) (x y : Int) : cell (t + 1) x y = Nat.testBit {rule} (bit (cell t x y)",
        "    + 2 * (bit (cell t (x + 1) y) + bit (cell t (x - 1) y) + bit (cell t x (y + 1)) + bit (cell t x (y - 1))))"
        " := rfl",
        "",
        "/-- The plane far from the seed. -/",
        f"def bg (t : Nat) : Bool := {bg}",
        "",
        "set_option linter.unusedVariables false in",
        "/-- From stage t0 on, the cells that differ from the background. -/",
        "def law (t : Nat) (x y : Int) : Prop :=",
        "    " + law_prop(law),
        "",
        # a law over many table entries is a long disjunction: its instance outgrows the default search size
        "set_option synthInstance.maxSize 100000 in",
        "set_option synthInstance.maxHeartbeats 4000000 in",
        "instance (t : Nat) (x y : Int) : Decidable (law t x y) := by unfold law; infer_instance",
        "",
    ]
    if bg == "false":
        # a fresh `show` rather than `simp only [bg]`: simp leaves t inside the `if` instances, and decide refuses
        bg_proof = [
            f"  show Nat.testBit {rule} (bit false + 2 * (bit false + bit false + bit false + bit false)) = false",
            "  decide",
        ]
    elif bg.startswith("decide (0"):
        bg_proof = [
            "  cases t with",
            "  | zero => decide",
            "  | succ n =>",
            "    simp only [bg, show 0 < n + 1 from Nat.succ_pos n, show 0 < n + 1 + 1 from Nat.succ_pos _, decide_true, bit]",
            "    decide",
        ]
    else:
        bg_proof = [
            "  unfold bg",
            "  rcases Nat.mod_two_eq_zero_or_one t with h | h",
            "  · have h1 : (t + 1) % 2 = 1 := by omega",
            "    simp only [h, h1, bit]",
            "    decide",
            "  · have h1 : (t + 1) % 2 = 0 := by omega",
            "    simp only [h, h1, bit]",
            "    decide",
        ]
    xs = " ∨ ".join(f"x = {v}" for v in range(-t0, t0 + 1))
    ys = " ∨ ".join(f"y = {v}" for v in range(-t0, t0 + 1))
    pat = " | ".join(["rfl"] * (2 * t0 + 1))
    lines += [
        "/-- The rule keeps the background. -/",
        f"theorem bg_step (t : Nat) : Nat.testBit {rule} (bit (bg t) + 2 * (bit (bg t) + bit (bg t) + bit (bg t) + bit (bg t)))",
        "    = bg (t + 1) := by",
        *bg_proof,
        "",
        "/-- Outside the light cone of the seed the plane is the background. -/",
        "theorem cone (t : Nat) : ∀ x y : Int, (t : Int) < (x.natAbs : Int) + (y.natAbs : Int) → cell t x y = bg t := by",
        "  induction t with",
        "  | zero =>",
        "    intro x y h",
        "    have h0 : ¬ (x = 0 ∧ y = 0) := by omega",
        "    simp [cell, h0, bg]",
        "  | succ t ih =>",
        "    intro x y h",
        "    rw [cell_succ, ih x y (by omega), ih (x + 1) y (by omega), ih (x - 1) y (by omega), ih x (y + 1) (by omega),",
        "      ih x (y - 1) (by omega)]",
        "    exact bg_step t",
        "",
        f"set_option maxHeartbeats {HEARTBEATS} in",
        f"/-- Stage {t0}, checked cell by cell inside the cone. -/",
        f"theorem base (x y : Int) : cell {t0} x y = (bg {t0} ^^ decide (law {t0} x y)) := by",
        f"  by_cases hin : (x.natAbs : Int) + (y.natAbs : Int) ≤ {t0}",
        f"  · have ex : {xs} := by omega",
        f"    have ey : {ys} := by omega",
        f"    rcases ex with {pat} <;> rcases ey with {pat} <;> first | decide | (exfalso; omega)",
        f"  · rw [cone {t0} x y (by omega)]",
        f"    have hl : ¬ law {t0} x y := by unfold law; first | omega | simp",
        "    simp [hl]",
        "",
        f"set_option maxHeartbeats {HEARTBEATS} in",
        "set_option linter.unusedVariables false in",
        "/-- The induction step: the law at stage t gives the law at stage t + 1. -/",
        f"theorem step (t : Nat) (ht : {t0} ≤ t) (h : ∀ x y : Int, cell t x y = (bg t ^^ decide (law t x y)))",
        "    (x y : Int) : cell (t + 1) x y = (bg (t + 1) ^^ decide (law (t + 1) x y)) := by",
        "  rw [cell_succ, h x y, h (x + 1) y, h (x - 1) y, h x (y + 1), h x (y - 1)]",
    ]
    if bg == "false":
        lines += ["  have hb : bg t = false := rfl", "  have hb' : bg (t + 1) = false := rfl"]
        lines.append(SPLIT.format(P="law t", Q="law (t + 1)", unfold="law"))
    elif bg.startswith("decide (0"):
        lines += [
            "  have hb : bg t = true := by unfold bg; simp only [decide_eq_true_eq, decide_eq_false_iff_not] <;> omega",  # t >= t0 >= 1
            "  have hb' : bg (t + 1) = true := by simp [bg]",
        ]
        lines.append(SPLIT.format(P="law t", Q="law (t + 1)", unfold="law"))
    else:
        lines += [
            "  rcases Nat.mod_two_eq_zero_or_one t with hp | hp",
            "  · have hb : bg t = false := by unfold bg; simp only [decide_eq_true_eq, decide_eq_false_iff_not] <;> omega",
            "    have hb' : bg (t + 1) = true := by unfold bg; simp only [decide_eq_true_eq, decide_eq_false_iff_not] <;> omega",
            "  " + SPLIT.format(P="law t", Q="law (t + 1)", unfold="law").replace("\n", "\n  "),
            "  · have hb : bg t = true := by unfold bg; simp only [decide_eq_true_eq, decide_eq_false_iff_not] <;> omega",
            "    have hb' : bg (t + 1) = false := by unfold bg; simp only [decide_eq_true_eq, decide_eq_false_iff_not] <;> omega",
            "  " + SPLIT.format(P="law t", Q="law (t + 1)", unfold="law").replace("\n", "\n  "),
        ]
    lines += [
        "",
        f"/-- The picture law of Rule {rule}, for every stage from {t0} on. -/",
        f"theorem picture_from (k : Nat) : ∀ x y : Int, cell ({t0} + k) x y = (bg ({t0} + k) ^^ decide (law ({t0} + k) x y)) := by",
        "  induction k with",
        "  | zero =>",
        "    intro x y",
        "    rw [Nat.add_zero]",
        "    exact base x y",
        f"  | succ k ih => exact step ({t0} + k) (by omega) ih",
        "",
        f"theorem picture (t : Nat) (ht : {t0} ≤ t) (x y : Int) : cell t x y = (bg t ^^ decide (law t x y)) := by",
        f"  obtain ⟨k, rfl⟩ : ∃ k, t = {t0} + k := ⟨t - {t0}, by omega⟩",
        "  exact picture_from k x y",
        "",
        f"end {ns}",
        "",
    ]
    return "\n".join(lines)


def check(laws_path: Path, out_path: Path, threads: int = 8) -> dict:
    """Write and check the Lean file of every law in a laws file (rule -> law or null)."""
    sys.path.insert(0, str(ROOT))
    from semagram import lean

    laws = json.loads(laws_path.read_text(encoding="utf-8"))
    rules = sorted(int(r) for r, v in laws.items() if v)

    def one(rule: int):
        start = time.time()
        res = lean.check(
            lean_file(rule, laws[str(rule)]), project=lean.LEAN_PROJECT, use_cache=False, timeout_s=900
        )
        errors = [m.text[:300] for m in res.messages if m.severity == "error"]
        return rule, {
            "ok": res.ok and not errors,
            "seconds": round(time.time() - start, 1),
            "errors": errors[:2],
        }

    out = {}
    with ThreadPoolExecutor(threads) as pool:
        for rule, v in pool.map(one, rules):
            out[str(rule)] = v
            out_path.write_bytes((json.dumps(out, indent=0) + "\n").encode("utf-8"))
    print(f"G: Lean accepted {sum(v['ok'] for v in out.values())} of {len(out)} laws")
    return out


if __name__ == "__main__":
    if sys.argv[1] == "--check":
        check(Path(sys.argv[2]), Path(sys.argv[3]), int(sys.argv[4]) if len(sys.argv) > 4 else 8)
    else:
        rule = int(sys.argv[1])
        path = Path(sys.argv[2]) if len(sys.argv) > 2 else ROOT / "research" / "grid-proofs-ca.json"
        print(lean_file(rule, json.loads(path.read_text(encoding="utf-8"))[str(rule)]))
