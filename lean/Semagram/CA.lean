/-
Rule 261 and its 35 sisters: OEIS A271061 counts the ON cells of a two-dimensional cellular
automaton at stage 2^n - 1, and Lars Blomberg conjectured 4*4^n - 4*2^n for n > 0. The entry
lists 35 more rule numbers said to give the same sequence. This proves it for all 36 at once.
Semagram: a271061. Level: fact.

Found by the cycle driver in cycle C006 (role prover, strategy helper; see cycles/C006.md).
Shelved as Lean accepted it, with docstrings added. The definitions are the C006 formalizer's;
`ref*` is its independent list-based simulation, which the semagram's checks compare with.
-/
import Semagram.Telescope

namespace Semagram.CA

/-- A cell's value as a number: ON is 1, OFF is 0. -/
def bitOf (b : Bool) : Nat := if b then 1 else 0

/-- How many of the four orthogonal neighbours of (x, y) are ON. -/
def neighbours (f : Int → Int → Bool) (x y : Int) : Nat :=
  bitOf (f (x + 1) y) + bitOf (f (x - 1) y) + bitOf (f x (y + 1)) + bitOf (f x (y - 1))

/-- One step of the 5-cell outer-totalistic rule `r`: a cell's next value is bit v of `r`,
    where v = its own value + 2 * (ON neighbours), as in the entry's Mathematica program. -/
def step (r : Nat) (f : Int → Int → Bool) : Int → Int → Bool :=
  fun x y => r.testBit (bitOf (f x y) + 2 * neighbours f x y)

/-- Stage 0: one ON cell, at the origin, on an empty plane. -/
def origin : Int → Int → Bool := fun x y => x == 0 && y == 0

/-- Stage t of rule `r` on the infinite plane, started from `origin`. -/
def stage (r : Nat) : Nat → Int → Int → Bool
  | 0 => origin
  | t + 1 => step r (stage r t)

/-- The ON cells of `f` in the square |x|, |y| ≤ s: the entry's count at stage s. -/
def windowCount (f : Int → Int → Bool) (s : Nat) : Nat :=
  Semagram.Telescope.sumRange
    (fun i => Semagram.Telescope.sumRange
      (fun j => bitOf (f ((i : Int) - (s : Int)) ((j : Int) - (s : Int)))) (2 * s + 1))
    (2 * s + 1)

/-- Rule 261 and the 35 rule numbers the entry lists beside it. -/
def listed : List Nat :=
  [261, 269, 277, 285, 293, 301, 309, 317, 325, 333, 341, 349, 357, 365, 373, 381,
   413, 445, 477, 509,
   645, 653, 661, 669, 677, 685, 693, 701, 709, 717, 725, 733, 741, 749, 757, 765]

def refColumn (x : Int) (R : Nat) : Nat → List (Int × Int)
  | 0 => []
  | j + 1 => (x, Int.ofNat j - Int.ofNat R) :: refColumn x R j

def refBox (R : Nat) : Nat → List (Int × Int)
  | 0 => []
  | i + 1 => refColumn (Int.ofNat i - Int.ofNat R) R (2 * R + 1) ++ refBox R i

def refOn (on : List (Int × Int)) (x y : Int) : Bool :=
  on.any fun (p : Int × Int) => p.1 == x && p.2 == y

def refBit (on : List (Int × Int)) (x y : Int) : Nat :=
  if refOn on x y then 1 else 0

def refNext (r R : Nat) (on : List (Int × Int)) : List (Int × Int) :=
  (refBox R (2 * R + 1)).filter fun (p : Int × Int) =>
    (r / 2 ^ (refBit on p.1 p.2 + 2 * (refBit on (p.1 + 1) p.2 + refBit on (p.1 - 1) p.2
      + refBit on p.1 (p.2 + 1) + refBit on p.1 (p.2 - 1)))) % 2 == 1

def refRun (r R : Nat) : Nat → List (Int × Int)
  | 0 => [(0, 0)]
  | t + 1 => refNext r R (refRun r R t)

def refWindow (r R t : Nat) : Nat :=
  ((refRun r R t).filter fun (p : Int × Int) =>
    decide (p.1.natAbs ≤ t) && decide (p.2.natAbs ≤ t)).length

example : windowCount (stage 261 0) 0 = 1 := by decide
example : windowCount (stage 261 1) 1 + 4 * 2 = 4 * 4 := by decide
example : windowCount (stage 261 2) 2 = 1 := by decide
example : windowCount (stage 261 3) 3 + 4 * 4 = 4 * 16 := by decide
example : windowCount (stage 413 3) 3 + 4 * 4 = 4 * 16 := by decide
example : windowCount (stage 645 3) 3 + 4 * 4 = 4 * 16 := by decide

end Semagram.CA

namespace Semagram.CA

open Semagram.Telescope

/-- Every cell ON except the origin: the picture at every odd stage. -/
def hole : Int → Int → Bool := fun x y => !(x == 0 && y == 0)

def plus : Int → Int → Bool := fun x y =>
  (x == 0 && y == 0) || (x + 1 == 0 && y == 0) || (x - 1 == 0 && y == 0) ||
    (x == 0 && y + 1 == 0) || (x == 0 && y - 1 == 0)

theorem bitOf_tt : bitOf true = 1 := rfl
theorem bitOf_ff : bitOf false = 0 := rfl

theorem ca_beq_true {x : Int} (h : x = 0) : (x == 0) = true := beq_iff_eq.mpr h

theorem ca_beq_false {x : Int} (h : x ≠ 0) : (x == 0) = false := by
  cases hb : (x == 0)
  · rfl
  · exact absurd (beq_iff_eq.mp hb) h

theorem ca_cases5 (x : Int) : x ≤ -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ 2 ≤ x := by omega

theorem ca_cases7 (x : Int) :
    x ≤ -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ 3 ≤ x := by omega

set_option maxHeartbeats 4000000 in

theorem step_origin (r : Nat) (h0 : r.testBit 0 = true) (h1 : r.testBit 1 = false)
    (h2 : r.testBit 2 = true) : step r origin = hole := by
  funext x y
  simp only [step, neighbours, origin, hole]
  rcases ca_cases5 x with hx | hx | hx | hx | hx <;>
  rcases ca_cases5 y with hy | hy | hy | hy | hy <;>
  simp (disch := omega) only [ca_beq_true, ca_beq_false, bitOf_tt, bitOf_ff, Bool.and_true,
    Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false,
    Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.reduceAdd, Nat.reduceMul,
    h0, h1, h2]

set_option maxHeartbeats 4000000 in

theorem step_hole_A (r : Nat) (h7 : r.testBit 7 = false) (h8 : r.testBit 8 = true)
    (h9 : r.testBit 9 = false) : step r hole = origin := by
  funext x y
  simp only [step, neighbours, origin, hole]
  rcases ca_cases5 x with hx | hx | hx | hx | hx <;>
  rcases ca_cases5 y with hy | hy | hy | hy | hy <;>
  simp (disch := omega) only [ca_beq_true, ca_beq_false, bitOf_tt, bitOf_ff, Bool.and_true,
    Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false,
    Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.reduceAdd, Nat.reduceMul,
    h7, h8, h9]

set_option maxHeartbeats 4000000 in

theorem step_hole_C (r : Nat) (h7 : r.testBit 7 = true) (h8 : r.testBit 8 = false)
    (h9 : r.testBit 9 = true) : step r hole = hole := by
  funext x y
  simp only [step, neighbours, hole]
  rcases ca_cases5 x with hx | hx | hx | hx | hx <;>
  rcases ca_cases5 y with hy | hy | hy | hy | hy <;>
  simp (disch := omega) only [ca_beq_true, ca_beq_false, bitOf_tt, bitOf_ff, Bool.and_true,
    Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false,
    Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.reduceAdd, Nat.reduceMul,
    h7, h8, h9]

set_option maxHeartbeats 4000000 in

theorem step_hole_B (r : Nat) (h7 : r.testBit 7 = true) (h8 : r.testBit 8 = true)
    (h9 : r.testBit 9 = false) : step r hole = plus := by
  funext x y
  simp only [step, neighbours, hole, plus]
  rcases ca_cases5 x with hx | hx | hx | hx | hx <;>
  rcases ca_cases5 y with hy | hy | hy | hy | hy <;>
  simp (disch := omega) only [ca_beq_true, ca_beq_false, bitOf_tt, bitOf_ff, Bool.and_true,
    Bool.and_false, Bool.true_and, Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or,
    Bool.false_or, Bool.not_true, Bool.not_false,
    Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.reduceAdd, Nat.reduceMul,
    h7, h8, h9]

set_option maxHeartbeats 8000000 in

theorem step_plus (r : Nat) (h0 : r.testBit 0 = true) (h2 : r.testBit 2 = true)
    (h3 : r.testBit 3 = true) (h4 : r.testBit 4 = true) (h9 : r.testBit 9 = false) :
    step r plus = hole := by
  funext x y
  simp only [step, neighbours, hole, plus]
  rcases ca_cases7 x with hx | hx | hx | hx | hx | hx | hx <;>
  rcases ca_cases7 y with hy | hy | hy | hy | hy | hy | hy <;>
  simp (disch := omega) only [ca_beq_true, ca_beq_false, bitOf_tt, bitOf_ff, Bool.and_true,
    Bool.and_false, Bool.true_and, Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or,
    Bool.false_or, Bool.not_true, Bool.not_false,
    Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.reduceAdd, Nat.reduceMul,
    h0, h2, h3, h4, h9]

theorem listed_bits : ∀ r ∈ listed,
    r.testBit 0 = true ∧ r.testBit 1 = false ∧ r.testBit 2 = true ∧
    ((r.testBit 7 = false ∧ r.testBit 8 = true ∧ r.testBit 9 = false) ∨
     (r.testBit 7 = true ∧ r.testBit 8 = false ∧ r.testBit 9 = true) ∨
     (r.testBit 3 = true ∧ r.testBit 4 = true ∧ r.testBit 7 = true ∧ r.testBit 8 = true ∧
       r.testBit 9 = false)) := by
  decide

theorem odd_stage (r : Nat) (hO : step r origin = hole) (hH : step r (step r hole) = hole)
    (m : Nat) : stage r (2 * m + 1) = hole := by
  induction m with
  | zero => exact hO
  | succ k ih =>
    have e : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
    rw [e]
    show step r (step r (stage r (2 * k + 1))) = hole
    rw [ih]
    exact hH

theorem winSumConst (g : Nat → Nat) (c n : Nat) (h : ∀ i, i < n → g i = c) :
    sumRange g n = c * n := by
  induction n with
  | zero => exact (Nat.mul_zero c).symm
  | succ m ih =>
    have ih' := ih (fun i hi => h i (by omega))
    have hm := h m (by omega)
    show sumRange g m + g m = c * (m + 1)
    rw [Nat.mul_add, Nat.mul_one]
    omega

theorem winSumHole (g : Nat → Nat) (c k n : Nat) (hk : k < n)
    (h : ∀ i, i < n → i ≠ k → g i = c) (hg : g k + 1 = c) :
    sumRange g n + 1 = c * n := by
  induction n with
  | zero => omega
  | succ m ih =>
    show sumRange g m + g m + 1 = c * (m + 1)
    rw [Nat.mul_add, Nat.mul_one]
    by_cases hkm : k < m
    · have ih' := ih hkm (fun i hi hik => h i (by omega) hik)
      have hm := h m (by omega) (by omega)
      omega
    · have hkm' : k = m := by omega
      have hs := winSumConst g c m (fun i hi => h i (by omega) (by omega))
      rw [hkm'] at hg
      omega

theorem hole_row (i j s : Nat) (h : i ≠ s) :
    bitOf (hole ((i : Int) - (s : Int)) ((j : Int) - (s : Int))) = 1 := by
  have hx : ((i : Int) - (s : Int) == 0) = false := ca_beq_false (by omega)
  simp only [hole, hx, Bool.false_and, Bool.not_false, bitOf_tt]

theorem hole_col (s j : Nat) (h : j ≠ s) :
    bitOf (hole ((s : Int) - (s : Int)) ((j : Int) - (s : Int))) = 1 := by
  have hy : ((j : Int) - (s : Int) == 0) = false := ca_beq_false (by omega)
  simp only [hole, hy, Bool.and_false, Bool.not_false, bitOf_tt]

theorem hole_mid (s : Nat) :
    bitOf (hole ((s : Int) - (s : Int)) ((s : Int) - (s : Int))) + 1 = 1 := by
  have hx : ((s : Int) - (s : Int) == 0) = true := ca_beq_true (by omega)
  simp only [hole, hx, Bool.and_true, Bool.not_true, bitOf_ff, Nat.zero_add]

theorem window_hole (s : Nat) : windowCount hole s + 1 = (2 * s + 1) * (2 * s + 1) := by
  unfold windowCount
  apply winSumHole _ (2 * s + 1) s (2 * s + 1) (by omega)
  · intro i _ his
    have h := winSumConst
      (fun j => bitOf (hole ((i : Int) - (s : Int)) ((j : Int) - (s : Int)))) 1 (2 * s + 1)
      (fun j _ => hole_row i j s his)
    rw [Nat.one_mul] at h
    exact h
  · have h := winSumHole
      (fun j => bitOf (hole ((s : Int) - (s : Int)) ((j : Int) - (s : Int)))) 1 s (2 * s + 1)
      (by omega) (fun j _ hjs => hole_col s j hjs) (hole_mid s)
    rw [Nat.one_mul] at h
    exact h

theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ]; omega

theorem four_pow (n : Nat) : 4 ^ n = 2 ^ n * 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have e2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have e4 : 4 ^ (k + 1) = 4 ^ k * 4 := by rw [Nat.pow_succ]
    rw [e2, e4, ih]
    simp only [Nat.add_mul, Nat.mul_add]
    omega

theorem final_arith (W s q : Nat) (hW : W + 1 = (2 * s + 1) * (2 * s + 1)) (hq : s + 1 = q) :
    W + 4 * q = 4 * (q * q) := by
  subst hq
  simp only [Nat.two_mul, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at hW ⊢
  omega

theorem rule261_conjecture : ∀ r, r ∈ listed → ∀ n s, 1 ≤ n → s + 1 = 2 ^ n →
    windowCount (stage r s) s + 4 * 2 ^ n = 4 * 4 ^ n := by
  intro r hr n s hn hs
  obtain ⟨h0, h1, h2, hfam⟩ := listed_bits r hr
  have hO : step r origin = hole := step_origin r h0 h1 h2
  have hH : step r (step r hole) = hole := by
    rcases hfam with ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h3, h4, h7, h8, h9⟩
    · rw [step_hole_A r h7 h8 h9]; exact hO
    · rw [step_hole_C r h7 h8 h9]; exact step_hole_C r h7 h8 h9
    · rw [step_hole_B r h7 h8 h9]; exact step_plus r h0 h2 h3 h4 h9
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hp := pow2_pos k
  have hs' : s = 2 * (2 ^ k - 1) + 1 := by
    have e : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
    omega
  have hst : stage r s = hole := by
    rw [hs']
    exact odd_stage r hO hH (2 ^ k - 1)
  rw [hst, four_pow]
  exact final_arith _ s _ (window_hole s) hs

end Semagram.CA
