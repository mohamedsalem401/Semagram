"""G3: a digit automaton, proved in Lean by induction on the binary digits.

G2 (grid-proofs-lean2.py) proves a table law by splitting on a cell's situation. G3 proves a
picture that finder D (grid-digits.py) gave as a digit automaton A: the cell at stage t and
(x, y) is A's output after it reads the binary digits of t, |x| and |y|, lowest first.

- `A q t n m` is defined by recursion on the digits. Its tables are numbers in the file.
- The main proof is an induction on t. Its step needs A itself to obey the rule: A at stage t + 1
  is the rule applied to A at the cell and its four neighbours, where at n = 0 both neighbours in
  x sit at 1 (and the same for m).
- That is proved by a second induction, on the digits. A *product state* holds six tracks, one for
  each of the cell one stage later, the cell and its four neighbours. A track is an automaton
  state and the carries of its offsets (t + 1, n + 1, n - 1, ...). Reading one digit triple of
  (t, n, m) moves every track; the arithmetic of that move is proved once, by `omega`, for any
  rule. Python lists the reachable product states. Lean checks by `decide +kernel` that the list
  is closed under reading a triple, and that the rule holds on every state once the digits run
  out.
- Stage 0 is proved the same way, with one track.

Run: python research/grid-proofs-lean3.py RULE [digits.json]          (prints the Lean file)
     python research/grid-proofs-lean3.py --check digits.json out.json [threads] [timeout s] [GB] [r1,r2,...]
"""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import threading
import time
from collections import deque
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DIGITS = ROOT / "research" / "grid-digits.json"

# A track is (q, et, ex, ey): an automaton state and the carry of each coordinate plus 1, so
# 0, 1, 2 stand for -1, 0, +1. The six tracks of a product state, in order:
TRACKS = ("up", "c", "xp", "xm", "yp", "ym")


def init(zx: int, zy: int) -> tuple:
    """The product state before any digit: n = 0 when zx, m = 0 when zy."""
    return (zx, zy, (0, 2, 1, 1), (0, 1, 1, 1), (0, 1, 2, 1), (0, 1, 2 if zx else 0, 1), (0, 1, 1, 2),
            (0, 1, 1, 2 if zy else 0))  # fmt: skip


def step_track(delta, tr, a, b, c):
    q, et, ex, ey = tr
    st, sx, sy = a + et + 1, b + ex + 1, c + ey + 1
    return (delta[q][st % 2 + 2 * (sx % 2) + 4 * (sy % 2)], st // 2, sx // 2, sy // 2)


def step(delta, p, a, b, c):
    return (p[0], p[1], *(step_track(delta, tr, a, b, c) for tr in p[2:]))


def allowed(p):
    return [
        (a, b, c) for a in (0, 1) for b in (0, 1) for c in (0, 1) if not (p[0] and b) and not (p[1] and c)
    ]


def product(delta) -> tuple[list[tuple], dict[tuple, int]]:
    """The product states reachable from the four starts, and the index of each one's successors."""
    states = [init(zx, zy) for zy in (0, 1) for zx in (0, 1)]  # index zx + 2 zy
    index = {p: i for i, p in enumerate(states)}
    nxt = {}
    queue = deque(range(len(states)))
    while queue:
        i = queue.popleft()
        for a, b, c in allowed(states[i]):
            p = step(delta, states[i], a, b, c)
            if p not in index:
                index[p] = len(states)
                states.append(p)
                queue.append(index[p])
            nxt[(i, a + 2 * b + 4 * c)] = index[p]
    return states, nxt


def base_holds(rule, delta, out, p) -> bool:
    """The rule on the six tracks once every digit has been read (t = n = m = 0)."""
    tracks = p[2:]
    if any(e > 2 for tr in tracks for e in tr[1:]):
        return False
    if any(e < 1 for tr in tracks for e in tr[1:]):
        return True  # a carry of -1 at 0: no such cell
    v = [out[delta[q][(et - 1) + 2 * (ex - 1) + 4 * (ey - 1)]] for q, et, ex, ey in tracks]
    return v[0] == (rule >> (v[1] + 2 * (v[2] + v[3] + v[4] + v[5]))) & 1


def stage0(delta, out) -> list[tuple[int, bool]]:
    """(state, all digits so far 0) reachable from the start reading t's digit 0."""
    seen, queue = {(0, True)}, deque([(0, True)])
    while queue:
        q, z = queue.popleft()
        for b in (0, 1):
            for c in (0, 1):
                s = (delta[q][2 * b + 4 * c], z and b == 0 and c == 0)
                if s not in seen:
                    seen.add(s)
                    queue.append(s)
    return sorted(seen)


def width(n: int) -> int:
    return max(1, (n - 1).bit_length())


def pack(values, w) -> int:
    v = 0
    for i, x in enumerate(values):
        assert 0 <= x < 2**w
        v |= x << (w * i)
    return v


def lean_file(rule: int, auto: dict) -> tuple[str, dict]:
    delta, out = auto["delta"], auto["out"]
    k = len(delta)
    assert all(out[delta[q][0]] == out[q] for q in range(k)), "not zero-stable"
    states, nxt = product(delta)
    bad = [p for p in states if not base_holds(rule, delta, out, p)]
    assert not bad, f"the rule fails on product state {bad[0]}"
    z0 = stage0(delta, out)
    assert all(out[q] == z for q, z in z0), "stage 0 fails"
    qb = width(k)
    tb = qb + 6
    e = 2 + 6 * tb
    n = len(states)
    nb = width(n)

    def code(p):
        v = p[0] | p[1] << 1
        for j, (q, et, ex, ey) in enumerate(p[2:]):
            v |= (q | et << qb | ex << (qb + 2) | ey << (qb + 4)) << (2 + j * tb)
        return v

    codes = pack([code(p) for p in states], e)
    table = pack([nxt.get((i, d), 0) for i in range(n) for d in range(8)], nb)
    dtab = pack([delta[q][d] for q in range(k) for d in range(8)], qb)
    outs = pack(out, 1)
    z0s = ", ".join(f"({q}, {int(z)})" for q, z in z0)
    dec = ", ".join(f"Tr.dec c {2 + j * tb}" for j in range(6))
    inits = {
        zx + 2 * zy: "⟨"
        + ", ".join([str(zx), str(zy)] + [f"⟨{q}, {a}, {b}, {c}⟩" for q, a, b, c in init(zx, zy)[2:]])
        + "⟩"
        for zx in (0, 1)
        for zy in (0, 1)
    }
    sub = {
        "RULE": str(rule),
        "K": str(k),
        "QB": str(qb),
        "QW": str(2**qb),
        "DELTA": hex(dtab),
        "OUTS": hex(outs),
        "Z0": z0s,
        "NP": str(n),
        "E": str(e),
        "EW": hex(2**e),
        "CODES": hex(codes),
        "NB": str(nb),
        "NW": str(2**nb),
        "NEXT": hex(table),
        "DEC": dec,
        "QB2": str(qb + 2),
        "QB4": str(qb + 4),
        **{f"INIT{i}": v for i, v in inits.items()},
    }
    text = TEMPLATE
    for key in sorted(sub, key=len, reverse=True):
        text = text.replace("@" + key + "@", sub[key])
    return text, {"states": k, "product": n, "stage0": len(z0)}


TEMPLATE = r"""/-
Rule @RULE@: the digit automaton that finder D found (research/grid-digits.py), proved by the file
research/grid-proofs-lean3.py wrote, with no hand edit. At every stage t, the cell at (x, y) is
the output of the automaton A after it reads the binary digits of t, |x| and |y|, lowest first.
-/
namespace Semagram.Digits.R@RULE@

set_option linter.unusedVariables false

/-- A cell's value as a number: ON is 1, OFF is 0. -/
def bit (b : Bool) : Nat := if b then 1 else 0

/-- Stage t of Rule @RULE@ from one ON cell: the next value is bit (own + 2 * ON neighbours) of @RULE@. -/
def cell : Nat → Int → Int → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | t + 1, x, y => Nat.testBit @RULE@ (bit (cell t x y)
      + 2 * (bit (cell t (x + 1) y) + bit (cell t (x - 1) y) + bit (cell t x (y + 1)) + bit (cell t x (y - 1))))

theorem cell_succ (t : Nat) (x y : Int) : cell (t + 1) x y = Nat.testBit @RULE@ (bit (cell t x y)
    + 2 * (bit (cell t (x + 1) y) + bit (cell t (x - 1) y) + bit (cell t x (y + 1)) + bit (cell t x (y - 1)))) := rfl

/-! ## The automaton: @K@ states, start 0 -/

/-- The transitions, @QB@ bits each: entry 8 q + d is the state after q reads the digit triple
d = (digit of t) + 2 (digit of n) + 4 (digit of m). -/
def DELTA : Nat := @DELTA@

def delta (q d : Nat) : Nat := if q < @K@ then (DELTA >>> (@QB@ * (8 * q + d))) % @QW@ else q

/-- Bit q is the output of state q. -/
def OUTS : Nat := @OUTS@

def out (q : Nat) : Bool := Nat.testBit OUTS q

/-- The automaton's output after it reads t, n and m, lowest digit first, from state q. -/
def A (q t n m : Nat) : Bool :=
  if h : t = 0 ∧ n = 0 ∧ m = 0 then out q
  else A (delta q (t % 2 + 2 * (n % 2) + 4 * (m % 2))) (t / 2) (n / 2) (m / 2)
termination_by t + n + m
decreasing_by omega

theorem out_delta_zero (q : Nat) : out (delta q 0) = out q := by
  by_cases h : q < @K@
  · revert q; decide +kernel
  · simp [delta, h]

theorem A_zero (q : Nat) : A q 0 0 0 = out q := by
  rw [A]; simp

theorem A_step (q t n m : Nat) :
    A q t n m = A (delta q (t % 2 + 2 * (n % 2) + 4 * (m % 2))) (t / 2) (n / 2) (m / 2) := by
  by_cases h : t = 0 ∧ n = 0 ∧ m = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h
    rw [A_zero, A_zero, out_delta_zero]
  · rw [A]
    simp [h]

theorem A_congr {q q' t t' n n' m m' : Nat} (hq : q = q') (ht : t = t') (hn : n = n') (hm : m = m') :
    A q t n m = A q' t' n' m' := by
  subst hq ht hn hm; rfl

/-! ## Stage 0: A reads t = 0 as the single seed cell -/

/-- (state, 1 if every digit so far is 0), reachable from the start while t's digits are 0. -/
def Z0 : List (Nat × Nat) := [@Z0@]

/-- Read the digits b of n and c of m, with t's digit 0. -/
def z0next (p : Nat × Nat) (b c : Nat) : Nat × Nat :=
  (delta p.1 (2 * b + 4 * c), if b = 0 ∧ c = 0 then p.2 else 0)

def z0step (p : Nat × Nat) (b c : Nat) : Prop := z0next p b c ∈ Z0

instance (p : Nat × Nat) (b c : Nat) : Decidable (z0step p b c) := by unfold z0step; infer_instance

theorem z0_closed : ∀ p ∈ Z0, ∀ b, b < 2 → ∀ c, c < 2 → z0step p b c := by decide +kernel

theorem z0_base : ∀ p ∈ Z0, out p.1 = decide (p.2 = 1) := by decide +kernel

theorem z0_inv : ∀ s n m, n + m ≤ s → ∀ p ∈ Z0, A p.1 0 n m = decide (p.2 = 1 ∧ n = 0 ∧ m = 0) := by
  intro s
  induction s with
  | zero =>
    intro n m h p hp
    obtain ⟨rfl, rfl⟩ : n = 0 ∧ m = 0 := by omega
    rw [A_zero, z0_base p hp]
    apply decide_eq_decide.mpr; omega
  | succ s ih =>
    intro n m h p hp
    by_cases hz : n = 0 ∧ m = 0
    · obtain ⟨rfl, rfl⟩ := hz
      rw [A_zero, z0_base p hp]
      apply decide_eq_decide.mpr; omega
    · obtain ⟨q, z⟩ := p
      have hn : A (delta q (2 * (n % 2) + 4 * (m % 2))) 0 (n / 2) (m / 2)
          = decide ((if n % 2 = 0 ∧ m % 2 = 0 then z else 0) = 1 ∧ n / 2 = 0 ∧ m / 2 = 0) :=
        ih (n / 2) (m / 2) (by omega) _ (z0_closed _ hp (n % 2) (by omega) (m % 2) (by omega))
      rw [A_step, A_congr (q' := delta q (2 * (n % 2) + 4 * (m % 2))) (t' := 0) (by simp) (by simp) rfl rfl, hn]
      apply decide_eq_decide.mpr
      split <;> omega

theorem stage0 (n m : Nat) : A 0 0 n m = decide (n = 0 ∧ m = 0) := by
  have h : A 0 0 n m = decide (1 = 1 ∧ n = 0 ∧ m = 0) :=
    z0_inv (n + m) n m (Nat.le_refl _) (0, 1) (by decide +kernel)
  rw [h]
  apply decide_eq_decide.mpr; omega

/-! ## Tracks: A at a cell whose coordinates are offset by carries -/

/-- An automaton state, and each coordinate's carry plus 1 (0, 1, 2 stand for -1, 0, +1). -/
structure Tr where
  q : Nat
  et : Nat
  ex : Nat
  ey : Nat
deriving DecidableEq

/-- A at (t + carry, n + carry, m + carry). -/
def Tr.val (r : Tr) (t n m : Nat) : Bool := A r.q (t + r.et - 1) (n + r.ex - 1) (m + r.ey - 1)

/-- No coordinate is negative. -/
def Tr.ok (r : Tr) (t n m : Nat) : Prop := 1 ≤ t + r.et ∧ 1 ≤ n + r.ex ∧ 1 ≤ m + r.ey

/-- Read the low digits a, b, c of t, n, m. -/
def Tr.step (r : Tr) (a b c : Nat) : Tr :=
  ⟨delta r.q ((a + r.et + 1) % 2 + 2 * ((b + r.ex + 1) % 2) + 4 * ((c + r.ey + 1) % 2)),
    (a + r.et + 1) / 2, (b + r.ex + 1) / 2, (c + r.ey + 1) / 2⟩

theorem Tr.step_spec (r : Tr) (t n m : Nat) (h : r.ok t n m) :
    (r.step (t % 2) (n % 2) (m % 2)).ok (t / 2) (n / 2) (m / 2) ∧
      r.val t n m = (r.step (t % 2) (n % 2) (m % 2)).val (t / 2) (n / 2) (m / 2) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [Tr.step]; omega
  · simp only [Tr.step]; omega
  · simp only [Tr.step]; omega
  · simp only [Tr.val, Tr.step]
    rw [A_step]
    exact A_congr (congrArg (delta r.q) (by omega)) (by omega) (by omega) (by omega)

/-- The value of a track once every digit has been read. -/
def Tr.bv (r : Tr) : Bool := out (delta r.q ((r.et - 1) + 2 * (r.ex - 1) + 4 * (r.ey - 1)))

theorem Tr.val_zero (r : Tr) (hs : r.et ≤ 2 ∧ r.ex ≤ 2 ∧ r.ey ≤ 2) (h : r.ok 0 0 0) :
    r.val 0 0 0 = r.bv := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Tr.val, Tr.bv]
  rw [A_step, ← A_zero]
  exact A_congr (congrArg (delta r.q) (by omega)) (by omega) (by omega) (by omega)

theorem Tr.val_mk (q et ex ey t n m t' n' m' : Nat) (h1 : t + et - 1 = t') (h2 : n + ex - 1 = n')
    (h3 : m + ey - 1 = m') : (Tr.mk q et ex ey).val t n m = A q t' n' m' := by
  subst h1 h2 h3; rfl

/-! ## Product states: the cell one stage later, the cell, and its four neighbours -/

/-- zx = 1 means n = 0, so both x-neighbours are at 1; zy the same for m. -/
structure Pr where
  zx : Nat
  zy : Nat
  up : Tr
  c : Tr
  xp : Tr
  xm : Tr
  yp : Tr
  ym : Tr
deriving DecidableEq

def Pr.ok (p : Pr) (t n m : Nat) : Prop :=
  (p.zx = 1 → n = 0) ∧ (p.zy = 1 → m = 0) ∧ p.up.ok t n m ∧ p.c.ok t n m ∧ p.xp.ok t n m ∧
    p.xm.ok t n m ∧ p.yp.ok t n m ∧ p.ym.ok t n m

/-- The rule holds on the six tracks. -/
def Pr.rel (p : Pr) (t n m : Nat) : Prop :=
  p.up.val t n m = Nat.testBit @RULE@ (bit (p.c.val t n m) + 2 * (bit (p.xp.val t n m) + bit (p.xm.val t n m)
    + bit (p.yp.val t n m) + bit (p.ym.val t n m)))

def Pr.step (p : Pr) (a b c : Nat) : Pr :=
  ⟨p.zx, p.zy, p.up.step a b c, p.c.step a b c, p.xp.step a b c, p.xm.step a b c, p.yp.step a b c,
    p.ym.step a b c⟩

theorem Pr.step_spec (p : Pr) (t n m : Nat) (h : p.ok t n m) :
    (p.step (t % 2) (n % 2) (m % 2)).ok (t / 2) (n / 2) (m / 2) ∧
      (p.rel t n m ↔ (p.step (t % 2) (n % 2) (m % 2)).rel (t / 2) (n / 2) (m / 2)) := by
  obtain ⟨hx, hy, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨k1, v1⟩ := Tr.step_spec _ t n m h1
  obtain ⟨k2, v2⟩ := Tr.step_spec _ t n m h2
  obtain ⟨k3, v3⟩ := Tr.step_spec _ t n m h3
  obtain ⟨k4, v4⟩ := Tr.step_spec _ t n m h4
  obtain ⟨k5, v5⟩ := Tr.step_spec _ t n m h5
  obtain ⟨k6, v6⟩ := Tr.step_spec _ t n m h6
  refine ⟨⟨fun e => ?_, fun e => ?_, k1, k2, k3, k4, k5, k6⟩, ?_⟩
  · have := hx e; omega
  · have := hy e; omega
  · simp only [Pr.rel, Pr.step]
    rw [v1, v2, v3, v4, v5, v6]

/-- Every carry is at most +1. -/
def Tr.small (r : Tr) : Prop := r.et ≤ 2 ∧ r.ex ≤ 2 ∧ r.ey ≤ 2

instance (r : Tr) : Decidable r.small := by unfold Tr.small; infer_instance

/-- No carry is -1. -/
def Tr.okz (r : Tr) : Prop := 1 ≤ r.et ∧ 1 ≤ r.ex ∧ 1 ≤ r.ey

instance (r : Tr) : Decidable r.okz := by unfold Tr.okz; infer_instance

/-- The rule, once every digit has been read, and every carry at most +1. -/
def Pr.base (p : Pr) : Prop :=
  p.up.small ∧ p.c.small ∧ p.xp.small ∧ p.xm.small ∧ p.yp.small ∧ p.ym.small ∧
  (¬(p.up.okz ∧ p.c.okz ∧ p.xp.okz ∧ p.xm.okz ∧ p.yp.okz ∧ p.ym.okz) ∨
    p.up.bv = Nat.testBit @RULE@ (bit p.c.bv + 2 * (bit p.xp.bv + bit p.xm.bv + bit p.yp.bv + bit p.ym.bv)))

instance (p : Pr) : Decidable p.base := by unfold Pr.base; infer_instance

theorem Tr.okz_of (r : Tr) (h : r.ok 0 0 0) : r.okz := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by omega, by omega, by omega⟩

theorem Pr.base_rel (p : Pr) (hb : p.base) (h : p.ok 0 0 0) : p.rel 0 0 0 := by
  obtain ⟨-, -, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨s1, s2, s3, s4, s5, s6, hr⟩ := hb
  simp only [Pr.rel]
  rw [Tr.val_zero _ s1 h1, Tr.val_zero _ s2 h2, Tr.val_zero _ s3 h3, Tr.val_zero _ s4 h4,
    Tr.val_zero _ s5 h5, Tr.val_zero _ s6 h6]
  rcases hr with hr | hr
  · exact absurd ⟨Tr.okz_of _ h1, Tr.okz_of _ h2, Tr.okz_of _ h3, Tr.okz_of _ h4, Tr.okz_of _ h5,
      Tr.okz_of _ h6⟩ hr
  · exact hr

/-! ## The reachable product states, read from numbers -/

def fld (c k w : Nat) : Nat := (c >>> k) % w

def Tr.dec (c k : Nat) : Tr := ⟨fld c k @QW@, fld c (k + @QB@) 4, fld c (k + @QB2@) 4, fld c (k + @QB4@) 4⟩

/-- Entry i, @E@ bits: product state i. -/
def CODES : Nat := @CODES@

def PS (i : Nat) : Pr :=
  let c := fld CODES (@E@ * i) @EW@
  ⟨fld c 0 2, fld c 1 2, @DEC@⟩

/-- Entry 8 i + d, @NB@ bits: the product state that state i reaches on the digit triple d. -/
def NEXT : Nat := @NEXT@

def NX (i d : Nat) : Nat := fld NEXT (@NB@ * (8 * i + d)) @NW@

/-- The number of reachable product states. -/
def NP : Nat := @NP@

def Pr.closed (i a b c : Nat) : Prop :=
  ((PS i).zx = 1 → b = 0) → ((PS i).zy = 1 → c = 0) →
    (PS i).step a b c = PS (NX i (a + 2 * b + 4 * c)) ∧ NX i (a + 2 * b + 4 * c) < NP

instance (i a b c : Nat) : Decidable (Pr.closed i a b c) := by unfold Pr.closed; infer_instance

theorem closed_all : ∀ i, i < NP → ∀ a, a < 2 → ∀ b, b < 2 → ∀ c, c < 2 → Pr.closed i a b c := by
  decide +kernel

theorem base_all : ∀ i, i < NP → (PS i).base := by
  decide +kernel

theorem inv : ∀ s t n m, t + n + m ≤ s → ∀ i, i < NP → (PS i).ok t n m → (PS i).rel t n m := by
  intro s
  induction s with
  | zero =>
    intro t n m hs i hi hok
    obtain ⟨rfl, rfl, rfl⟩ : t = 0 ∧ n = 0 ∧ m = 0 := by omega
    exact Pr.base_rel _ (base_all i hi) hok
  | succ s ih =>
    intro t n m hs i hi hok
    by_cases hz : t = 0 ∧ n = 0 ∧ m = 0
    · obtain ⟨rfl, rfl, rfl⟩ := hz
      exact Pr.base_rel _ (base_all i hi) hok
    · obtain ⟨hstep, hlt⟩ := closed_all i hi (t % 2) (by omega) (n % 2) (by omega) (m % 2) (by omega)
        (fun e => by have := hok.1 e; omega) (fun e => by have := hok.2.1 e; omega)
      obtain ⟨hok', hrel⟩ := Pr.step_spec _ t n m hok
      rw [hrel, hstep]
      rw [hstep] at hok'
      exact ih (t / 2) (n / 2) (m / 2) (by omega) _ hlt hok'

/-! ## The automaton obeys the rule -/

theorem PS0 : PS 0 = @INIT0@ := by decide +kernel
theorem PS1 : PS 1 = @INIT1@ := by decide +kernel
theorem PS2 : PS 2 = @INIT2@ := by decide +kernel
theorem PS3 : PS 3 = @INIT3@ := by decide +kernel

theorem nx_zero {n : Nat} (h : n = 0) : (if n = 0 then n + 1 else n - 1) = n + 1 := by simp [h]

theorem nx_pos {n : Nat} (h : ¬n = 0) : (if n = 0 then n + 1 else n - 1) = n - 1 := by simp [h]

theorem local_rule (t n m : Nat) : A 0 (t + 1) n m = Nat.testBit @RULE@ (bit (A 0 t n m)
    + 2 * (bit (A 0 t (n + 1) m) + bit (A 0 t (if n = 0 then n + 1 else n - 1) m)
      + bit (A 0 t n (m + 1)) + bit (A 0 t n (if m = 0 then m + 1 else m - 1)))) := by
  by_cases hn : n = 0 <;> by_cases hm : m = 0
  · have h := inv _ t n m (Nat.le_refl _) 3 (by decide) (by rw [PS3]; simp only [Pr.ok, Tr.ok]; omega)
    rw [PS3] at h
    simp only [Pr.rel] at h
    rw [Tr.val_mk 0 2 1 1 t n m (t + 1) n m (by omega) (by omega) (by omega),
      Tr.val_mk 0 1 1 1 t n m t n m (by omega) (by omega) (by omega),
      Tr.val_mk 0 1 2 1 t n m t (n + 1) m (by omega) (by omega) (by omega),
      Tr.val_mk 0 1 1 2 t n m t n (m + 1) (by omega) (by omega) (by omega)] at h
    rw [nx_zero hn, nx_zero hm]; exact h
  · have h := inv _ t n m (Nat.le_refl _) 1 (by decide) (by rw [PS1]; simp only [Pr.ok, Tr.ok]; omega)
    rw [PS1] at h
    simp only [Pr.rel] at h
    rw [Tr.val_mk 0 2 1 1 t n m (t + 1) n m (by omega) (by omega) (by omega),
      Tr.val_mk 0 1 1 1 t n m t n m (by omega) (by omega) (by omega),
      Tr.val_mk 0 1 2 1 t n m t (n + 1) m (by omega) (by omega) (by omega),
      Tr.val_mk 0 1 1 2 t n m t n (m + 1) (by omega) (by omega) (by omega),
      Tr.val_mk 0 1 1 0 t n m t n (m - 1) (by omega) (by omega) (by omega)] at h
    rw [nx_zero hn, nx_pos hm]; exact h
  · have h := inv _ t n m (Nat.le_refl _) 2 (by decide) (by rw [PS2]; simp only [Pr.ok, Tr.ok]; omega)
    rw [PS2] at h
    simp only [Pr.rel] at h
    rw [Tr.val_mk 0 2 1 1 t n m (t + 1) n m (by omega) (by omega) (by omega),
      Tr.val_mk 0 1 1 1 t n m t n m (by omega) (by omega) (by omega),
      Tr.val_mk 0 1 2 1 t n m t (n + 1) m (by omega) (by omega) (by omega),
      Tr.val_mk 0 1 0 1 t n m t (n - 1) m (by omega) (by omega) (by omega),
      Tr.val_mk 0 1 1 2 t n m t n (m + 1) (by omega) (by omega) (by omega)] at h
    rw [nx_pos hn, nx_zero hm]; exact h
  · have h := inv _ t n m (Nat.le_refl _) 0 (by decide) (by rw [PS0]; simp only [Pr.ok, Tr.ok]; omega)
    rw [PS0] at h
    simp only [Pr.rel] at h
    rw [Tr.val_mk 0 2 1 1 t n m (t + 1) n m (by omega) (by omega) (by omega),
      Tr.val_mk 0 1 1 1 t n m t n m (by omega) (by omega) (by omega),
      Tr.val_mk 0 1 2 1 t n m t (n + 1) m (by omega) (by omega) (by omega),
      Tr.val_mk 0 1 0 1 t n m t (n - 1) m (by omega) (by omega) (by omega),
      Tr.val_mk 0 1 1 2 t n m t n (m + 1) (by omega) (by omega) (by omega),
      Tr.val_mk 0 1 1 0 t n m t n (m - 1) (by omega) (by omega) (by omega)] at h
    rw [nx_pos hn, nx_pos hm]; exact h

/-! ## The picture: every cell of every stage is A's output -/

theorem nbx (t m : Nat) (x : Int) : bit (A 0 t (x + 1).natAbs m) + bit (A 0 t (x - 1).natAbs m)
    = bit (A 0 t (x.natAbs + 1) m) + bit (A 0 t (if x.natAbs = 0 then x.natAbs + 1 else x.natAbs - 1) m) := by
  rcases Int.lt_trichotomy x 0 with h | h | h
  · rw [nx_pos (by omega), show (x + 1).natAbs = x.natAbs - 1 by omega,
      show (x - 1).natAbs = x.natAbs + 1 by omega, Nat.add_comm]
  · subst h; rfl
  · rw [nx_pos (by omega), show (x + 1).natAbs = x.natAbs + 1 by omega,
      show (x - 1).natAbs = x.natAbs - 1 by omega]

theorem nby (t n s : Nat) (y : Int) : s + bit (A 0 t n (y + 1).natAbs) + bit (A 0 t n (y - 1).natAbs)
    = s + bit (A 0 t n (y.natAbs + 1)) + bit (A 0 t n (if y.natAbs = 0 then y.natAbs + 1 else y.natAbs - 1)) := by
  rcases Int.lt_trichotomy y 0 with h | h | h
  · rw [nx_pos (by omega), show (y + 1).natAbs = y.natAbs - 1 by omega,
      show (y - 1).natAbs = y.natAbs + 1 by omega]
    omega
  · subst h; rfl
  · rw [nx_pos (by omega), show (y + 1).natAbs = y.natAbs + 1 by omega,
      show (y - 1).natAbs = y.natAbs - 1 by omega]

/-- Rule @RULE@'s picture: at every stage t, the cell at (x, y) is A's output on t, |x| and |y|. -/
theorem picture (t : Nat) : ∀ x y : Int, cell t x y = A 0 t x.natAbs y.natAbs := by
  induction t with
  | zero =>
    intro x y
    rw [stage0]
    simp only [cell]
    by_cases h1 : x = 0 <;> by_cases h2 : y = 0 <;> simp [h1, h2]
  | succ t ih =>
    intro x y
    rw [cell_succ, ih x y, ih (x + 1) y, ih (x - 1) y, ih x (y + 1), ih x (y - 1), nbx, nby, local_rule]

end Semagram.Digits.R@RULE@

#print axioms Semagram.Digits.R@RULE@.picture
"""


def _guarded_run(path: Path, cwd: Path, timeout: int, gb: float) -> tuple[str, str, int, str]:
    """`lake env lean --json path`, stopped past the timeout or when its lean process passes gb GB."""
    from semagram import lean as leanlib

    proc = subprocess.Popen(
        [leanlib.find_tool("lake"), "env", "lean", "--json", str(path)],
        cwd=cwd,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        encoding="utf-8",
    )
    stopped = []

    def watch():
        start = time.time()
        while proc.poll() is None:
            if time.time() - start > timeout:
                stopped.append("timeout")
            elif _lean_gb(path.name) > gb:
                stopped.append(f"memory past {gb} GB")
            if stopped:
                subprocess.run(["taskkill", "/F", "/T", "/PID", str(proc.pid)], capture_output=True)
                return
            time.sleep(2)

    w = threading.Thread(target=watch, daemon=True)
    w.start()
    out, err = proc.communicate()
    w.join()
    return out, err, proc.returncode, (stopped[0] if stopped else "")


def _lean_gb(name: str) -> float:
    """The working set, in GB, of the lean.exe that checks the file called name."""
    q = (
        "Get-CimInstance Win32_Process -Filter \"Name='lean.exe'\" | "
        f"Where-Object {{ $_.CommandLine -like '*{name}*' }} | "
        "Measure-Object -Property WorkingSetSize -Sum | ForEach-Object { $_.Sum }"
    )
    r = subprocess.run(["powershell", "-NoProfile", "-Command", q], capture_output=True, text=True)
    try:
        return float(r.stdout.strip() or 0) / 1e9
    except ValueError:
        return 0.0


def check(digits_path: Path, out_path: Path, threads: int = 2, timeout: int = 1800, gb: float = 8.0,
          rules: list[int] | None = None) -> dict:  # fmt: skip
    """Write and check the Lean file of every passing automaton; a stopped run resumes."""
    sys.path.insert(0, str(ROOT))
    from semagram import lean as leanlib

    found = json.loads(digits_path.read_text(encoding="utf-8"))["rules"]
    todo = rules or sorted(int(r) for r, v in found.items() if v.get("check", {}).get("passed"))
    project = leanlib.LEAN_PROJECT
    scratch = project / ".scratch"
    scratch.mkdir(exist_ok=True)

    def one(rule: int):
        start = time.time()
        try:
            code, size = lean_file(rule, found[str(rule)])
        except AssertionError as e:
            return rule, {"ok": False, "seconds": 0, "errors": [f"not written: {e}"]}
        fd, name = tempfile.mkstemp(suffix=".lean", prefix=f"digits_R{rule}_", dir=scratch)
        path = Path(name)
        with open(fd, "w", encoding="utf-8", newline="\n") as f:
            f.write(code)
        try:
            out, err, rc, stopped = _guarded_run(path, project, timeout, gb)
        finally:
            path.unlink(missing_ok=True)
        msgs = leanlib.parse_messages(out)
        errors = [m.text[:300] for m in msgs if m.severity == "error"]
        if err.strip():
            errors.append(err.strip()[:300])
        if stopped:
            errors.insert(0, f"stopped: {stopped}")
        axioms = next((a for m in msgs if (a := leanlib.parse_axioms(m.text)) is not None), None)
        ok = (
            rc == 0
            and not errors
            and not leanlib.find_escapes(code)
            and axioms is not None
            and set(axioms) <= leanlib.STANDARD_AXIOMS
        )
        return rule, {
            "ok": ok,
            "seconds": round(time.time() - start, 1),
            **size,
            "axioms": axioms,
            "errors": errors[:2],
        }

    out = json.loads(out_path.read_text(encoding="utf-8")) if out_path.exists() else {}
    with ThreadPoolExecutor(threads) as pool:
        for job in as_completed([pool.submit(one, r) for r in todo if str(r) not in out]):
            rule, v = job.result()
            out[str(rule)] = v
            out = dict(sorted(out.items(), key=lambda kv: int(kv[0])))
            out_path.write_bytes((json.dumps(out, indent=0) + "\n").encode("utf-8"))
            print(rule, v["ok"], v["seconds"], flush=True)
    print(f"G3: Lean accepted {sum(v['ok'] for v in out.values())} of {len(out)} automata")
    return out


if __name__ == "__main__":
    if sys.argv[1] == "--check":
        a = sys.argv[4:]
        rules = [int(r) for r in a[3].split(",")] if len(a) > 3 else None
        check(
            Path(sys.argv[2]),
            Path(sys.argv[3]),
            *(int(v) for v in a[:2]),
            *(float(v) for v in a[2:3]),
            rules=rules,
        )
    else:
        rule = int(sys.argv[1])
        path = Path(sys.argv[2]) if len(sys.argv) > 2 else DIGITS
        found = json.loads(path.read_text(encoding="utf-8"))["rules"][str(rule)]
        text, size = lean_file(rule, found)
        sys.stderr.write(json.dumps(size) + "\n")
        sys.stdout.buffer.write(text.encode("utf-8"))
