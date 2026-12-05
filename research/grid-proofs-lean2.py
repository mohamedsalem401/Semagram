"""G2: a picture law, proved in Lean by cases on a cell's situation.

G (grid-proofs-lean.py) splits the induction step on the law at the five cells the rule reads and
the cell it writes, and asks `omega` to close each case. A law over many table entries makes that
split explode. G2 splits on the cell's *situation* instead: a few small numbers, each a clamped
quantity or a residue, from which every feature of the cell, of its four neighbours and of itself
one stage later can be read off.

- Each feature of a neighbour is a formula in the centre's situation. Python checks every formula
  on a large box of cells first; Lean proves it with `omega`.
- Each number has a cases lemma, proved once: it lists every value with a linear fact about the
  cell (`x ≤ -2`, `x = -1`, ..., or `y % 3 = 1`). The step splits on these lemmas one at a time.
  Where Python never saw a combination, `omega` shows from the facts so far that it cannot occur,
  so Python's sample is never trusted. In each final case every number is known, and `decide`
  evaluates the rule.
- Stage t0 is checked cell by cell inside the light cone, and by the same split outside it.

Run: python research/grid-proofs-lean2.py RULE [laws.json]          (prints the Lean file)
     python research/grid-proofs-lean2.py --check laws.json out.json [threads] [timeout seconds]
     python research/grid-proofs-lean2.py --count laws.json            (cases per law)
"""

from __future__ import annotations

import importlib.util
import itertools
import json
import math
import sys
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
_spec = importlib.util.spec_from_file_location("gplean", ROOT / "research" / "grid-proofs-lean.py")
G1 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(G1)

# ---------------------------------------------------------------- expressions
# An expression is a tuple: ("lit", n), ("var", name), or (op, args...). The same tree is evaluated
# by numpy here and printed as Lean, so the formula Python checks is the formula Lean proves.

RAW = ("t", "x", "y")


def lit(n):
    return n if isinstance(n, tuple) else ("lit", n)


def var(name):
    return ("var", name)


def add(a, b):
    return ("add", lit(a), lit(b))


def sub(a, b):
    return ("sub", lit(a), lit(b))


def mul(k, a):
    return lit(a) if k == 1 else ("mul", k, lit(a))


def mod(a, m):
    return ("mod", lit(a), m)


def clamp(lo, hi, a):
    return ("clamp", lo, hi, lit(a))


def nabs(a):
    return ("abs", lit(a))


def mx(a, b):
    return ("max", lit(a), lit(b))


def mn(a, b):
    return ("min", lit(a), lit(b))


def ite(c, a, b):
    return ("ite", c, lit(a), lit(b))


def le(a, b):
    return ("le", lit(a), lit(b))


def eq(a, b):
    return ("eq", lit(a), lit(b))


def lor(a, b):
    return ("or", a, b)


def ev(e, env):
    op = e[0]
    if op == "lit":
        return e[1]
    if op == "var":
        return env[e[1]]
    if op in ("add", "sub", "max", "min", "le", "eq", "or"):
        a, b = ev(e[1], env), ev(e[2], env)
        return {
            "add": lambda: a + b,
            "sub": lambda: a - b,
            "max": lambda: np.maximum(a, b),
            "min": lambda: np.minimum(a, b),
            "le": lambda: a <= b,
            "eq": lambda: a == b,
            "or": lambda: a | b,
        }[op]()
    if op == "mul":
        return e[1] * ev(e[2], env)
    if op == "mod":
        return ev(e[1], env) % e[2]
    if op == "clamp":
        return np.clip(ev(e[3], env), e[1], e[2])
    if op == "abs":
        return np.abs(ev(e[1], env))
    if op == "ite":
        return np.where(ev(e[1], env), ev(e[2], env), ev(e[3], env))
    raise ValueError(op)


def lean(e, bare: bool = False) -> str:
    """Lean text of an expression; with bare, a component is its name (a variable of phi)."""
    if bare:
        return _lean(e, lambda c: c)
    return _lean(e, lambda c: f"({c} t x y)")


def _lean(e, comp) -> str:
    op = e[0]
    lean = lambda a: _lean(a, comp)  # noqa: E731
    if op == "lit":
        return str(e[1]) if e[1] >= 0 else f"({e[1]})"
    if op == "var":
        return {"t": "(t : Int)", "x": "x", "y": "y"}.get(e[1]) or comp(e[1])
    if op == "abs":
        inner = e[1]
        if inner[0] == "var" and inner[1] in ("x", "y"):
            return f"({inner[1]}.natAbs : Int)"
        return f"(({lean(inner)}).natAbs : Int)"
    if op == "mul":
        return f"({e[1]} * {lean(e[2])})"
    if op == "mod":
        return f"({lean(e[1])} % {e[2]})"
    if op == "clamp":
        return f"(clampI ({e[1]}) ({e[2]}) {lean(e[3])})"
    if op == "ite":
        return f"(if {lean(e[1])} then {lean(e[2])} else {lean(e[3])})"
    sym = {"add": "+", "sub": "-", "le": "≤", "eq": "=", "or": "∨"}
    if op in sym:
        return f"({lean(e[1])} {sym[op]} {lean(e[2])})"
    return f"({op} {lean(e[1])} {lean(e[2])})"  # max, min


# ---------------------------------------------------------------- features and situations

T, X, Y = var("t"), var("x"), var("y")
AX, AY = nabs(X), nabs(Y)
QUANT = {
    "x": X,
    "y": Y,
    "x + y": add(X, Y),
    "x - y": sub(X, Y),
    "|x|": AX,
    "|y|": AY,
    "|x| + |y|": add(AX, AY),
    "|x| - |y|": sub(AX, AY),
    "t": T,
}
DIRS = ("self", "xp", "xm", "yp", "ym", "up")
LEAN_AT = {
    "self": "t x y",
    "xp": "t (x + 1) y",
    "xm": "t (x - 1) y",
    "yp": "t x (y + 1)",
    "ym": "t x (y - 1)",
    "up": "(t + 1) x y",
}


def moved(d: str, env: dict) -> dict:
    t, x, y = env["t"], env["x"], env["y"]
    return {
        "self": dict(t=t, x=x, y=y),
        "xp": dict(t=t, x=x + 1, y=y),
        "xm": dict(t=t, x=x - 1, y=y),
        "yp": dict(t=t, x=x, y=y + 1),
        "ym": dict(t=t, x=x, y=y - 1),
        "up": dict(t=t + 1, x=x, y=y),
    }[d]


def parse(name: str):
    """A feature name of tool L or L2 -> (kind, details)."""
    wide = name.endswith(" (wide)")
    base = name.removesuffix(" (wide)")
    lo, hi = (-2, 6) if wide else (-1, 3)
    edges = {
        "t - |x| - |y|": ("sum", 1),
        "t - 2|x| - 2|y|": ("sum", 2),
        "t - max(|x|, |y|)": ("max", 1),
        "t - 2 max(|x|, |y|)": ("max", 2),
    }
    if base in edges:
        kind, s = edges[base]
        return kind, dict(s=s, lo=lo, hi=hi)
    if name == "on an axis":
        return "axis", {}
    if name == "on a diagonal":
        return "diag", {}
    if name == "min(|x|, |y|)":
        return "min", {}
    q, m = name.rsplit(" mod ", 1)
    return "res", dict(q=q, m=int(m))


def _sign_step(d: str, xs: str, r, up_down=(1, -1)):
    """|q| one step in direction d: +1 moving away from 0, -1 towards it (xs: which coordinate)."""
    c = var("cX" if xs == "x" else "cY")
    a, b = up_down
    if d == ("xp" if xs == "x" else "yp"):
        return ite(le(0, c), add(r, a), add(r, b))
    if d == ("xm" if xs == "x" else "ym"):
        return ite(le(c, 0), add(r, a), add(r, b))
    return r


class Law:
    """A law, its situation components, and the transfer formula of every feature."""

    def __init__(self, rule: int, law: dict):
        self.rule, self.law = rule, law
        self.bg = G1.background(rule)
        self.t0 = law["t0"]
        if self.bg.startswith("decide (0") and self.t0 == 0:
            self.t0 = 1
        self.kinds = [parse(n) for n in law["features"]]
        need: dict[str, int] = {}

        def want(c, k=1):
            need[c] = max(need.get(c, 0), k)

        tmods = [2] if self.bg == "decide (t % 2 = 1)" else []
        qmods: dict[str, list[int]] = {}
        self.edges: list[tuple] = []
        for kind, d in self.kinds:
            if kind == "axis":
                want("cX", 2), want("cY", 2)
            elif kind == "diag":
                want("cX"), want("cY"), want("cD", 2)
            elif kind == "min":
                want("cX"), want("cY"), want("cD"), want("cM")
            elif kind in ("sum", "max"):
                want("cX"), want("cY")
                if kind == "max":
                    want("cD")
                self.edges.append((kind, d["s"], d["lo"], d["hi"]))
            elif d["q"] == "t":
                tmods.append(d["m"])
            else:
                qmods.setdefault(d["q"], []).append(d["m"])
                if "|x|" in d["q"]:
                    want("cX")
                if "|y|" in d["q"]:
                    want("cY")
        comps: dict[str, tuple] = {}
        if tmods:
            comps["cT"] = mod(T, math.lcm(*tmods))
        for c, src in (("cX", X), ("cY", Y)):
            if c in need:
                comps[c] = clamp(-need[c], need[c], src)
        if "cD" in need:
            comps["cD"] = clamp(-need["cD"], need["cD"], sub(AX, AY))
        self.qname = {}
        for i, (q, ms) in enumerate(qmods.items()):
            self.qname[q] = f"cR{i}"
            comps[f"cR{i}"] = mod(QUANT[q], math.lcm(*ms))
        self.ename = {}
        for i, (kind, s, lo, hi) in enumerate(self.edges):
            self.ename[(kind, s, lo, hi)] = f"cE{i}"
            comps[f"cE{i}"] = clamp(lo - s, hi + s, self._edge_raw(kind, s))
        if "cM" in need:
            comps["cM"] = clamp(0, 4, mn(AX, AY))
        self.comps = comps
        self.raw = [self._raw(k, d) for k, d in self.kinds]
        self.transfer = [{dr: self._g(k, d, dr) for dr in DIRS} for k, d in self.kinds]

    @staticmethod
    def _edge_raw(kind, s):
        return sub(T, mul(s, mx(AX, AY))) if kind == "max" else sub(sub(T, mul(s, AX)), mul(s, AY))

    def _raw(self, kind, d):
        if kind == "axis":
            return ite(lor(eq(X, 0), eq(Y, 0)), 1, 0)
        if kind == "diag":
            return ite(eq(AX, AY), 1, 0)
        if kind == "min":
            return clamp(0, 3, mn(AX, AY))
        if kind in ("sum", "max"):
            return sub(clamp(d["lo"], d["hi"], self._edge_raw(kind, d["s"])), d["lo"])
        return mod(QUANT[d["q"]], d["m"])

    def _g(self, kind, d, dr):
        """The feature at the cell one step in direction dr, as a formula in the situation."""
        cx, cy, cd = var("cX"), var("cY"), var("cD")
        if kind == "axis":
            c = {
                "xp": lor(eq(cx, -1), eq(cy, 0)),
                "xm": lor(eq(cx, 1), eq(cy, 0)),
                "yp": lor(eq(cx, 0), eq(cy, -1)),
                "ym": lor(eq(cx, 0), eq(cy, 1)),
            }.get(dr, lor(eq(cx, 0), eq(cy, 0)))
            return ite(c, 1, 0)
        if kind == "diag":
            one = lambda v: ite(eq(cd, v), 1, 0)  # noqa: E731
            return {
                "xp": ite(le(0, cx), one(-1), one(1)),
                "xm": ite(le(cx, 0), one(-1), one(1)),
                "yp": ite(le(0, cy), one(1), one(-1)),
                "ym": ite(le(cy, 0), one(1), one(-1)),
            }.get(dr, one(0))
        if kind == "min":
            m = var("cM")
            grow_x = ite(le(cd, -1), add(m, 1), m)  # moving away from 0 along x
            shrink_x = ite(le(cd, 0), sub(m, 1), m)
            grow_y = ite(le(1, cd), add(m, 1), m)
            shrink_y = ite(le(0, cd), sub(m, 1), m)
            new = {
                "xp": ite(le(0, cx), grow_x, shrink_x),
                "xm": ite(le(cx, 0), grow_x, shrink_x),
                "yp": ite(le(0, cy), grow_y, shrink_y),
                "ym": ite(le(cy, 0), grow_y, shrink_y),
            }.get(dr, m)
            return clamp(0, 3, new)
        if kind in ("sum", "max"):
            s, lo, hi = d["s"], d["lo"], d["hi"]
            e = var(self.ename[(kind, s, lo, hi)])
            if kind == "sum":
                new = {
                    "xp": ite(le(0, cx), sub(e, s), add(e, s)),
                    "xm": ite(le(cx, 0), sub(e, s), add(e, s)),
                    "yp": ite(le(0, cy), sub(e, s), add(e, s)),
                    "ym": ite(le(cy, 0), sub(e, s), add(e, s)),
                    "up": add(e, 1),
                }.get(dr, e)
            else:
                away_x = ite(le(0, cd), sub(e, s), e)  # max grows when |x| >= |y|
                back_x = ite(le(1, cd), add(e, s), e)
                away_y = ite(le(cd, 0), sub(e, s), e)
                back_y = ite(le(cd, -1), add(e, s), e)
                new = {
                    "xp": ite(le(0, cx), away_x, back_x),
                    "xm": ite(le(cx, 0), away_x, back_x),
                    "yp": ite(le(0, cy), away_y, back_y),
                    "ym": ite(le(cy, 0), away_y, back_y),
                    "up": add(e, 1),
                }.get(dr, e)
            return sub(clamp(lo, hi, new), lo)
        q, m = d["q"], d["m"]
        if q == "t":
            r = var("cT")
            return mod(add(r, 1) if dr == "up" else r, m)
        r = var(self.qname[q])
        lin = {
            "x": {"xp": 1, "xm": -1},
            "y": {"yp": 1, "ym": -1},
            "x + y": {"xp": 1, "yp": 1, "xm": -1, "ym": -1},
            "x - y": {"xp": 1, "xm": -1, "yp": -1, "ym": 1},
        }
        if q in lin:
            k = lin[q].get(dr, 0)
            return mod(add(r, k) if k > 0 else sub(r, -k) if k < 0 else r, m)
        new = r
        if "|x|" in q:
            new = _sign_step(dr, "x", new)
        if q in ("|y|", "|x| + |y|"):
            new = _sign_step(dr, "y", new)
        if q == "|x| - |y|":
            new = _sign_step(dr, "y", new, (-1, 1))
        return mod(new, m)

    # ------------------------------------------------------------ checks in Python

    def box(self, t_lo: int, t_hi: int, r: int, outside: bool = False):
        t, x, y = np.meshgrid(
            np.arange(t_lo, t_hi + 1), np.arange(-r, r + 1), np.arange(-r, r + 1), indexing="ij"
        )
        t, x, y = t.ravel(), x.ravel(), y.ravel()
        if outside:
            keep = np.abs(x) + np.abs(y) > t
            t, x, y = t[keep], x[keep], y[keep]
        return dict(t=t, x=x, y=y)

    def validate(self) -> None:
        """Every transfer formula agrees with the feature of the moved cell, on every cell of a box."""
        env = self.box(0, 60, 40)
        cenv = {c: ev(e, env) for c, e in self.comps.items()}
        for i, (raw, g) in enumerate(zip(self.raw, self.transfer, strict=True)):
            for dr in DIRS:
                want = ev(raw, moved(dr, env))
                got = ev(g[dr], cenv)
                if not np.array_equal(
                    np.broadcast_to(want, env["x"].shape), np.broadcast_to(got, env["x"].shape)
                ):
                    bad = np.nonzero(
                        np.broadcast_to(want, env["x"].shape) != np.broadcast_to(got, env["x"].shape)
                    )[0][0]
                    cell = (int(env["t"][bad]), int(env["x"][bad]), int(env["y"][bad]))
                    raise AssertionError(
                        f"rule {self.rule}: feature {self.law['features'][i]} {dr} fails at {cell}"
                    )

    def names(self, outside: bool = False) -> list[str]:
        """The components to split on: all of them for the step; for the base, those the law reads."""
        if not outside:
            return list(self.comps)
        seen: set[str] = set()

        def walk(e):
            if e[0] == "var":
                seen.add(e[1])
            for a in e[1:]:
                if isinstance(a, tuple):
                    walk(a)

        for g in self.transfer:
            walk(g["self"])
        return [c for c in self.comps if c in seen]

    def situations(self, outside: bool = False) -> tuple[list[str], list[tuple[int, ...]]]:
        """The components to split on, in the order that needs the fewest cases, and the situations
        seen: from stage t0 on (the step), or at stage t0 outside the cone (the base)."""
        env = self.box(self.t0, self.t0, 90, True) if outside else self.box(self.t0, 160, 70)
        names = self.names(outside)
        if not names:
            return [], [()]
        cols = np.stack([np.broadcast_to(ev(self.comps[c], env), env["x"].shape) for c in names], axis=1)
        sits = [tuple(int(v) for v in row) for row in np.unique(cols, axis=0)]
        return _best_order(names, sits, [len(self.facts(c)) for c in names])

    def facts(self, c: str) -> dict[int, str]:
        """For each value of component c, the same fact said without max and min, as omega reads best."""
        e = self.comps[c]
        if e[0] == "clamp":
            lo, hi, inner = e[1], e[2], lean(e[3])
            return {
                v: f"{inner} ≤ {_int(lo)}"
                if v == lo
                else f"{_int(hi)} ≤ {inner}"
                if v == hi
                else f"{inner} = {_int(v)}"
                for v in range(lo, hi + 1)
            }
        return {v: f"{lean(e[1])} % {e[2]} = {v}" for v in range(e[2])}

    def cases_lemma(self, c: str) -> list[str]:
        """Component c takes one of its values, each with its fact: the split the tree makes."""
        f = self.facts(c)
        vs = sorted(f)
        out = [
            f"theorem {c}_cases (t : Nat) (x y : Int) :",
            "    " + " ∨\n    ".join(f"({f[v]} ∧ {c} t x y = {_int(v)})" for v in vs) + " := by",
            "  have hb : " + " ∨ ".join(f[v] for v in vs) + " := by omega",
            "  rcases hb with " + " | ".join(["a"] * len(vs)),
        ]
        for i, _ in enumerate(vs):
            pair = f"⟨a, by simp only [{c}, clampI] <;> omega⟩"
            out.append(
                "  · exact " + "Or.inr (" * i + (f"Or.inl {pair}" if i < len(vs) - 1 else pair) + ")" * i
            )
        return out

    # ------------------------------------------------------------ Lean

    def tree(
        self,
        names: list[str],
        sits: list[tuple],
        indent: str,
        hyps: list[tuple[str, str]] | None = None,
        depth: int = 0,
        cut: int | None = None,
        chunks: list | None = None,
    ) -> list[str]:
        """Split on the components one at a time, by their cases lemmas. A value never seen with the
        values above it is closed by omega from the facts; the others split further. In each final
        case every component is a number, and decide evaluates phi.

        With cut, a branch at that depth is closed by a lemma of its own (step_k), whose prefix of
        values and situations are added to chunks: Lean then holds one branch at a time.
        """
        hyps = hyps or []
        if cut is not None and depth == cut:
            chunks.append((tuple(sits[0][:depth]), sits))
            args = " ".join(f"{e} {h}" for e, h in hyps)
            return [f"{indent}exact step_{len(chunks) - 1} t x y ht {args}"]
        if depth == len(names):
            hs = ", ".join(h for _, h in hyps)
            return [f"{indent}{'rw [' + hs + '] <;> ' if hyps else ''}decide"]
        c, e, h = names[depth], f"e{depth}", f"h{depth}"
        seen = {s[depth] for s in sits}
        vs = sorted(self.facts(c))
        out = [f"{indent}rcases {c}_cases t x y with " + " | ".join([f"⟨{e}, {h}⟩"] * len(vs))]
        for v in vs:
            if v in seen:
                sub = [s for s in sits if s[depth] == v]
                body = self.tree(names, sub, indent + "  ", [*hyps, (e, h)], depth + 1, cut, chunks)
            else:
                body = [f"{indent}  exfalso; omega"]
            body[0] = indent + "· " + body[0][len(indent) + 2 :]
            out += body
        return out

    def lean_file(self) -> str:
        rule, t0, bg = self.rule, self.t0, self.bg
        ns = f"Semagram.Auto2.R{rule}"
        on = [k for k, v in self.law["table"].items() if v == 1]
        tab = ", ".join("[" + ", ".join(k.split(",")) + "]" for k in on)
        nf = len(self.raw)
        lines = [
            "/-",
            f"Rule {rule}: the picture law tool L or L2 found (research/grid-proofs-ca*.py), proved by the file",
            f"research/grid-proofs-lean2.py wrote, with no hand edit. From stage {t0} on, a cell differs from",
            "the background exactly where `law` holds.",
            "-/",
            f"namespace {ns}",
            "",
            "set_option linter.unusedVariables false",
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
            "/-- A value held between lo and hi. -/",
            "def clampI (lo hi z : Int) : Int := max lo (min hi z)",
            "",
            "/-! The law's features, numbered as in the law's table. -/",
            "",
        ]
        for i, (name, raw) in enumerate(zip(self.law["features"], self.raw, strict=True)):
            lines += [f"/-- {name} -/", f"def f{i} (t : Nat) (x y : Int) : Int := {lean(raw)}", ""]
        args = ", ".join(f"f{i} t x y" for i in range(nf))
        lines += [
            "/-- The table entries of the cells that differ from the background. -/",
            f"def TAB : List (List Int) := [{tab}]",
            "",
            "/-- From stage t0 on, the cells that differ from the background. -/",
            f"def law (t : Nat) (x y : Int) : Bool := TAB.contains [{args}]",
            "",
            "/-! The situation: a few small numbers from which every feature of the cell, its neighbours and",
            "its next stage can be read off. -/",
            "",
        ]
        for c, e in self.comps.items():
            lines += [f"def {c} (t : Nat) (x y : Int) : Int := {lean(e)}", ""]
        for c in self.comps:
            lines += [*self.cases_lemma(c), ""]
        unf = ", ".join(["clampI", *self.comps])
        for i in range(nf):
            for dr in DIRS:
                lines += [
                    f"theorem f{i}_{dr} (t : Nat) (x y : Int) : f{i} {LEAN_AT[dr]} = {lean(self.transfer[i][dr])} := by",
                    f"  simp only [f{i}, {unf}]",
                    "  repeat' split",
                    "  all_goals omega",
                    "",
                ]
        for dr in DIRS:
            gs = ", ".join(lean(self.transfer[i][dr]) for i in range(nf))
            rws = ", ".join(f"f{i}_{dr} t x y" for i in range(nf))
            lines += [
                f"theorem law_{dr} (t : Nat) (x y : Int) : law {LEAN_AT[dr]} = TAB.contains [{gs}] := by",
                f"  rw [law{', ' + rws if rws else ''}]",
                "",
            ]
        lines += [
            "/-- The rule keeps the background. -/",
            f"theorem bg_step (t : Nat) : Nat.testBit {rule} (bit (bg t) + 2 * (bit (bg t) + bit (bg t) + bit (bg t) + bit (bg t)))",
            "    = bg (t + 1) := by",
            *_bg_proof(rule, bg),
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
        ]
        xs = " ∨ ".join(f"x = {v}" if v >= 0 else f"x = ({v})" for v in range(-t0, t0 + 1))
        ys = " ∨ ".join(f"y = {v}" if v >= 0 else f"y = ({v})" for v in range(-t0, t0 + 1))
        pat = " | ".join(["rfl"] * (2 * t0 + 1))
        lines += [
            "set_option maxHeartbeats 0 in",
            f"/-- Stage {t0}: cell by cell inside the cone, and by the situation outside it. -/",
            f"theorem base (x y : Int) : cell {t0} x y = (bg {t0} ^^ law {t0} x y) := by",
            f"  by_cases hin : (x.natAbs : Int) + (y.natAbs : Int) ≤ {t0}",
            f"  · have ex : {xs} := by omega",
            f"    have ey : {ys} := by omega",
            f"    rcases ex with {pat} <;> rcases ey with {pat} <;> first | decide | (exfalso; omega)",
            f"  · rw [cone {t0} x y (by omega), law_self {t0} x y]",
        ]
        lines += [ln.replace(" t x y", f" {t0} x y") for ln in self.tree(*self.situations(True), "    ")]
        names = self.names()
        b0, b1 = {
            "false": ("false", "false"),
            "decide (t % 2 = 1)": ("(decide (cT % 2 = 1))", "(decide ((cT + 1) % 2 = 1))"),
        }.get(bg, ("true", "true"))

        def tab_at(dr):
            return "TAB.contains [" + ", ".join(lean(self.transfer[i][dr], True) for i in range(nf)) + "]"

        cells = " + ".join(f"bit ({b0} ^^ {tab_at(dr)})" for dr in ("xp", "xm", "yp", "ym"))
        lines += [
            "",
            "/-- The step at one cell, as a function of the cell's situation: true when the rule, applied to",
            "the law's values at the cell and its neighbours, gives the law's value one stage later. -/",
            f"def phi{' (' + ' '.join(names) + ' : Int)' if names else ''} : Bool :=",
            f"  Nat.testBit {rule} (bit ({b0} ^^ {tab_at('self')}) + 2 * ({cells}))",
            f"    == ({b1} ^^ {tab_at('up')})",
        ]
        snames, sits = self.situations()
        chunks: list = []
        step_tree = self.tree(snames, sits, "  ", cut=_cut(sits, len(snames)), chunks=chunks)
        phi_args = "".join(f" ({c} t x y)" for c in names)
        if chunks:
            lines += ["", "/-! The step, one branch of the situation at a time. -/"]
        for k, (prefix, sub) in enumerate(chunks):
            hs = " ".join(
                f"(e{i} : {self.facts(snames[i])[v]}) (h{i} : {snames[i]} t x y = {_int(v)})"
                for i, v in enumerate(prefix)
            )
            lines += [
                "",
                "set_option maxHeartbeats 0 in",
                f"theorem step_{k} (t : Nat) (x y : Int) (ht : {t0} ≤ t) {hs} :",
                f"    phi{phi_args} = true := by",
                *self.tree(snames, sub, "  ", [(f"e{i}", f"h{i}") for i in range(len(prefix))], len(prefix)),
            ]
        lines += [
            "",
            "set_option maxHeartbeats 0 in",
            "/-- The induction step: the law at stage t gives the law at stage t + 1. -/",
            f"theorem step (t : Nat) (ht : {t0} ≤ t) (h : ∀ x y : Int, cell t x y = (bg t ^^ law t x y))",
            "    (x y : Int) : cell (t + 1) x y = (bg (t + 1) ^^ law (t + 1) x y) := by",
            "  rw [cell_succ, h x y, h (x + 1) y, h (x - 1) y, h x (y + 1), h x (y - 1)]",
            "  rw [law_self t x y, law_xp t x y, law_xm t x y, law_yp t x y, law_ym t x y, law_up t x y]",
        ]
        if bg == "false":
            lines.append("  rw [show bg t = false from rfl, show bg (t + 1) = false from rfl]")
        elif bg.startswith("decide (0"):
            lines.append("  rw [show bg t = true by simp [bg]; omega, show bg (t + 1) = true by simp [bg]]")
        else:
            lines += [
                "  rw [show bg (t + 1) = decide ((cT t x y + 1) % 2 = 1) by",
                "      simp only [bg, cT]; apply decide_eq_decide.mpr; omega,",
                "    show bg t = decide (cT t x y % 2 = 1) by simp only [bg, cT]; apply decide_eq_decide.mpr; omega]",
            ]
        lines += ["  apply eq_of_beq", f"  show phi{phi_args} = true", *step_tree]
        lines += [
            "",
            f"/-- The picture law of Rule {rule}, for every stage from {t0} on. -/",
            f"theorem picture_from (k : Nat) : ∀ x y : Int, cell ({t0} + k) x y = (bg ({t0} + k) ^^ law ({t0} + k) x y) := by",
            "  induction k with",
            "  | zero =>",
            "    intro x y",
            "    rw [Nat.add_zero]",
            "    exact base x y",
            f"  | succ k ih => exact step ({t0} + k) (by omega) ih",
            "",
            f"theorem picture (t : Nat) (ht : {t0} ≤ t) (x y : Int) : cell t x y = (bg t ^^ law t x y) := by",
            f"  obtain ⟨k, rfl⟩ : ∃ k, t = {t0} + k := ⟨t - {t0}, by omega⟩",
            "  exact picture_from k x y",
            "",
            f"end {ns}",
            "",
        ]
        return "\n".join(lines)


CHUNK = 120  # the most final cases one theorem holds; a larger step is split into lemmas


def _cut(sits: list[tuple], n: int) -> int | None:
    """The depth at which every branch of the split has at most CHUNK final cases, or None for no split."""
    if len(sits) <= CHUNK:
        return None
    for d in range(1, n + 1):
        if max(Counter(s[:d] for s in sits).values()) <= CHUNK:
            return d
    return n


def _int(v: int) -> str:
    return str(v) if v >= 0 else f"({v})"


def _best_order(names: list[str], sits: list[tuple], sizes: list[int]) -> tuple[list[str], list[tuple]]:
    """Reorder the components so the split needs the fewest rcases and omega calls."""

    def cost(perm):
        rows = {tuple(s[i] for i in perm) for s in sits}
        total, level = 0, {()}
        for d, i in enumerate(perm):
            nxt = {r[: d + 1] for r in rows}
            total += len(level) + 3 * (len(level) * sizes[i] - len(nxt))  # rcases calls, omega calls
            level = nxt
        return total

    if len(names) <= 6:
        best = min(itertools.permutations(range(len(names))), key=cost)
    else:  # greedy: add the component that keeps the split cheapest so far
        best: tuple = ()
        while len(best) < len(names):
            best = min((best + (i,) for i in range(len(names)) if i not in best), key=cost)
    return [names[i] for i in best], sorted(tuple(s[i] for i in best) for s in sits)


def _bg_proof(rule: int, bg: str) -> list[str]:
    if bg == "false":
        return [
            f"  show Nat.testBit {rule} (bit false + 2 * (bit false + bit false + bit false + bit false)) = false",
            "  decide",
        ]
    if bg.startswith("decide (0"):
        return [
            "  cases t with",
            "  | zero => decide",
            "  | succ n =>",
            "    simp only [bg, show 0 < n + 1 from Nat.succ_pos n, show 0 < n + 1 + 1 from Nat.succ_pos _, decide_true, bit]",
            "    decide",
        ]
    return [
        "  unfold bg",
        "  rcases Nat.mod_two_eq_zero_or_one t with h | h",
        "  · have h1 : (t + 1) % 2 = 1 := by omega",
        "    simp only [h, h1, bit]",
        "    decide",
        "  · have h1 : (t + 1) % 2 = 0 := by omega",
        "    simp only [h, h1, bit]",
        "    decide",
    ]


def check(laws_path: Path, out_path: Path, threads: int = 4, timeout: int = 900) -> dict:
    """Write and check the Lean file of every law in a laws file (rule -> law or null).

    Rules already in the output file are kept and not checked again, so a stopped run resumes.
    """
    sys.path.insert(0, str(ROOT))
    from semagram import lean as leanlib

    laws = json.loads(laws_path.read_text(encoding="utf-8"))
    rules = sorted(int(r) for r, v in laws.items() if v)

    def one(rule: int):
        start = time.time()
        try:
            law = Law(rule, laws[str(rule)])
            law.validate()
            code = law.lean_file()
        except (AssertionError, KeyError) as e:
            return rule, {"ok": False, "seconds": 0, "errors": [f"not written: {e}"]}
        res = leanlib.check(code, project=leanlib.LEAN_PROJECT, use_cache=False, timeout_s=timeout)
        errors = [m.text[:300] for m in res.messages if m.severity == "error"]
        return rule, {
            "ok": res.ok and not errors,
            "seconds": round(time.time() - start, 1),
            "errors": errors[:2],
        }

    out = json.loads(out_path.read_text(encoding="utf-8")) if out_path.exists() else {}
    with ThreadPoolExecutor(threads) as pool:
        for job in as_completed([pool.submit(one, r) for r in rules if str(r) not in out]):
            rule, v = job.result()
            out[str(rule)] = v
            out = dict(sorted(out.items(), key=lambda kv: int(kv[0])))
            out_path.write_bytes((json.dumps(out, indent=0) + "\n").encode("utf-8"))
    print(f"G2: Lean accepted {sum(v['ok'] for v in out.values())} of {len(out)} laws")
    return out


if __name__ == "__main__":
    if sys.argv[1] == "--check":
        args = [int(a) for a in sys.argv[4:6]]
        check(Path(sys.argv[2]), Path(sys.argv[3]), *args)
    elif sys.argv[1] == "--count":
        laws = json.loads(Path(sys.argv[2]).read_text(encoding="utf-8"))
        for r, v in laws.items():
            if v:
                law = Law(int(r), v)
                law.validate()
                print(
                    r,
                    v["features"],
                    "step cases",
                    len(law.situations()[1]),
                    "base cases",
                    len(law.situations(True)[1]),
                )
    else:
        rule = int(sys.argv[1])
        path = Path(sys.argv[2]) if len(sys.argv) > 2 else ROOT / "research" / "grid-proofs-ca.json"
        law = Law(rule, json.loads(path.read_text(encoding="utf-8"))[str(rule)])
        law.validate()
        print(law.lean_file())
