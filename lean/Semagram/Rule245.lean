/-
Rules 245 and 501 leave a growing cross of holes: OEIS A271005 counts the ON cells of Rule 245 at
stage 2^n - 1, and Lars Blomberg conjectured 4*4^n - 6*2^n for n > 2. The entry says Rule 501
gives the same sequence. This proves both at once. From stage 3 on, every odd stage 2k + 1 is the
plane ON except a plus of OFF cells with arms of length k and, once k ≥ 3, the four cells
(±1, ±1); every even stage between is a thick plus alone. So the window at stage 2k + 1 misses
4k + 5 cells.
Semagram: a271005. Level: fact.

Found by the cycle driver in cycle C007 (role prover, strategy induction; see cycles/C007.md).
Shelved as Lean accepted it, with docstrings added, unused simp arguments dropped and two
deprecated lemma names replaced. The definitions are the C007 formalizer's. Of the three proofs
Lean accepted, the critic preferred prover-helper's, but it took about 150 s to compile against
about 30 s for this one, which uses the symmetry `glue` to check one quadrant only.

Not new: A. R. Cohen's preprint (Zenodo, 20 Nov 2026) proved A271005 for both rules first, by a
certified digit automaton (`a271005_formula`, `a271005_rule501`). This is an independent proof.
-/
import Semagram.CA

namespace Semagram.Automata

/-- A configuration of the plane: which cells are ON. -/
abbrev Cells := Int → Int → Bool

/-- Bit v of the rule number `r`. -/
def ruleBit (r v : Nat) : Bool := (r / 2 ^ v) % 2 == 1

/-- Stage 0: one ON cell, at the origin, on an empty plane. -/
def origin : Cells := fun x y => x == 0 && y == 0

/-- A cell's value as a number: ON is 1, OFF is 0. -/
def val (c : Cells) (x y : Int) : Nat := if c x y then 1 else 0

/-- How many of the four orthogonal neighbours of (x, y) are ON. -/
def nbrs (c : Cells) (x y : Int) : Nat :=
  val c (x + 1) y + val c (x - 1) y + val c x (y + 1) + val c x (y - 1)

/-- One step of the 5-cell outer-totalistic rule `r`: a cell's next value is bit v of `r`,
    where v = its own value + 2 * (ON neighbours), as in the entry's Mathematica program. -/
def step (r : Nat) (c : Cells) : Cells :=
  fun x y => ruleBit r (val c x y + 2 * nbrs c x y)

/-- Stage t of rule `r` on the infinite plane, started from `origin`. -/
def stage (r : Nat) : Nat → Cells
  | 0 => origin
  | t + 1 => step r (stage r t)

/-- The ON cells of `c` in the square |x|, |y| ≤ s: the entry's count at stage s. -/
def count (c : Cells) (s : Nat) : Nat :=
  Semagram.Telescope.sumRange
    (fun i => Semagram.Telescope.sumRange
      (fun j => val c (Int.ofNat i - Int.ofNat s) (Int.ofNat j - Int.ofNat s)) (2 * s + 1))
    (2 * s + 1)

example : count (stage 245 0) 0 = 1 := by decide
example : count (stage 245 1) 1 = 8 := by decide
example : count (stage 245 2) 2 = 4 := by decide
example : count (stage 245 3) 3 = 44 := by decide
example : count (stage 501 1) 1 = 8 := by decide
example : count (stage 501 3) 3 = 44 := by decide

end Semagram.Automata

namespace Semagram.Automata

open Semagram.Telescope (sumRange)

def bv (b : Bool) : Nat := if b then 1 else 0

theorem bv_t : bv true = 1 := rfl

theorem bv_f : bv false = 0 := rfl

theorem val_bv (c : Cells) (x y : Int) : val c x y = bv (c x y) := rfl

def absI (x : Int) : Int := if x < 0 then -x else x

theorem absI_pos {a : Int} (h : 0 ≤ a) : absI a = a := by
  unfold absI
  split <;> omega

theorem absI_neg {a : Int} (h : a < 0) : absI a = -a := by
  unfold absI
  split <;> omega

theorem absI_negx (x : Int) : absI (-x) = absI x := by
  unfold absI
  split <;> split <;> omega

def leb (a b : Int) : Bool := decide (a ≤ b)

theorem leb_t {a b : Int} (h : a ≤ b) : leb a b = true := by
  unfold leb
  exact decide_eq_true h

theorem leb_f {a b : Int} (h : b < a) : leb a b = false := by
  unfold leb
  exact decide_eq_false (by omega)

/-- The OFF cells at stage 2k + 1: a plus with arms of length k and, once k ≥ 3, the four
    cells (±1, ±1). -/
def offA (k : Nat) (x y : Int) : Bool :=
  (leb (absI y) 0 && leb (absI x) (k : Int)) || (leb (absI x) 0 && leb (absI y) (k : Int)) ||
    (leb 3 (k : Int) && leb (absI x) 1 && leb 1 (absI x) && leb (absI y) 1 && leb 1 (absI y))

/-- The ON cells at stage 2k + 2: a thick plus, the cells within 1 of an axis and at most k
    along it, with one more cell at the tip of each arm. -/
def onT (k : Nat) (x y : Int) : Bool :=
  (leb (absI y) 1 && leb (absI x) (k : Int)) || (leb (absI x) 1 && leb (absI y) (k : Int)) ||
    (leb (absI y) 0 && leb (absI x) ((k : Int) + 1) && leb ((k : Int) + 1) (absI x)) ||
    (leb (absI x) 0 && leb (absI y) ((k : Int) + 1) && leb ((k : Int) + 1) (absI y))

theorem offA_symx (k : Nat) (x y : Int) : offA k (-x) y = offA k x y := by
  simp only [offA, absI_negx]

theorem offA_symy (k : Nat) (x y : Int) : offA k x (-y) = offA k x y := by
  simp only [offA, absI_negx]

theorem onT_symx (k : Nat) (x y : Int) : onT k (-x) y = onT k x y := by
  simp only [onT, absI_negx]

theorem onT_symy (k : Nat) (x y : Int) : onT k x (-y) = onT k x y := by
  simp only [onT, absI_negx]

theorem noff_symx (k : Nat) (x y : Int) : (!offA k (-x) y) = !offA k x y := by
  rw [offA_symx]

theorem noff_symy (k : Nat) (x y : Int) : (!offA k x (-y)) = !offA k x y := by
  rw [offA_symy]

theorem step_symx (r : Nat) (c : Cells) (hc : ∀ x y, c (-x) y = c x y) (x y : Int) :
    step r c (-x) y = step r c x y := by
  have e1 : c (-x + 1) y = c (x - 1) y := by
    rw [show -x + 1 = -(x - 1) by omega]
    exact hc (x - 1) y
  have e2 : c (-x - 1) y = c (x + 1) y := by
    rw [show -x - 1 = -(x + 1) by omega]
    exact hc (x + 1) y
  simp only [step, nbrs, val_bv, e1, e2, hc]
  congr 1
  omega

theorem step_symy (r : Nat) (c : Cells) (hc : ∀ x y, c x (-y) = c x y) (x y : Int) :
    step r c x (-y) = step r c x y := by
  have e1 : c x (-y + 1) = c x (y - 1) := by
    rw [show -y + 1 = -(y - 1) by omega]
    exact hc x (y - 1)
  have e2 : c x (-y - 1) = c x (y + 1) := by
    rw [show -y - 1 = -(y + 1) by omega]
    exact hc x (y + 1)
  simp only [step, nbrs, val_bv, e1, e2, hc]
  congr 1
  omega

/-- Two configurations symmetric in both axes are equal if they agree on the quadrant x, y ≥ 0. -/
theorem glue (f g : Cells)
    (hfx : ∀ x y, f (-x) y = f x y) (hfy : ∀ x y, f x (-y) = f x y)
    (hgx : ∀ x y, g (-x) y = g x y) (hgy : ∀ x y, g x (-y) = g x y)
    (h : ∀ x y, 0 ≤ x → 0 ≤ y → f x y = g x y) : f = g := by
  funext x y
  rcases (show 0 ≤ x ∨ x < 0 by omega) with hx | hx <;>
    rcases (show 0 ≤ y ∨ y < 0 by omega) with hy | hy
  · exact h x y hx hy
  · rw [← hfy x y, ← hgy x y]
    exact h x (-y) hx (by omega)
  · rw [← hfx x y, ← hgx x y]
    exact h (-x) y (by omega) hy
  · rw [← hfx x y, ← hgx x y, ← hfy (-x) y, ← hgy (-x) y]
    exact h (-x) (-y) (by omega) (by omega)

theorem bits (r : Nat) (hr : r = 245 ∨ r = 501) :
    ruleBit r 0 = true ∧ ruleBit r 1 = false ∧ ruleBit r 2 = true ∧ ruleBit r 3 = false ∧
    ruleBit r 4 = true ∧ ruleBit r 5 = true ∧ ruleBit r 6 = true ∧ ruleBit r 7 = true ∧
    ruleBit r 9 = false := by
  rcases hr with rfl | rfl <;> decide

theorem rule_const (r : Nat) (h0 : ruleBit r 0 = true) (h9 : ruleBit r 9 = false) (b : Bool) :
    ruleBit r (bv b + 2 * (bv b + bv b + bv b + bv b)) = !b := by
  cases b
  · simp only [bv_f, Nat.reduceAdd, Nat.reduceMul, h0, Bool.not_false]
  · simp only [bv_t, Nat.reduceAdd, Nat.reduceMul, h9, Bool.not_true]

/-- The blinking background: OFF at even stages, ON at odd ones. -/
def bg : Nat → Bool
  | 0 => false
  | t + 1 => !bg t

/-- Outside the diamond |x| + |y| ≤ t, stage t is the background. -/
theorem far_bg (r : Nat) (h0 : ruleBit r 0 = true) (h9 : ruleBit r 9 = false) (t : Nat) :
    ∀ x y : Int,
      ((t : Int) < x + y ∨ (t : Int) < x - y ∨ (t : Int) < y - x ∨ (t : Int) < -x - y) →
      stage r t x y = bg t := by
  induction t with
  | zero =>
    intro x y h
    show (x == 0 && y == 0) = false
    by_cases hx : x = 0
    · simp only [Semagram.CA.ca_beq_false (show y ≠ 0 by omega), Bool.and_false]
    · simp only [Semagram.CA.ca_beq_false hx, Bool.false_and]
  | succ t ih =>
    intro x y h
    have e0 := ih x y (by omega)
    have e1 := ih (x + 1) y (by omega)
    have e2 := ih (x - 1) y (by omega)
    have e3 := ih x (y + 1) (by omega)
    have e4 := ih x (y - 1) (by omega)
    show ruleBit r (val (stage r t) x y + 2 * nbrs (stage r t) x y) = !bg t
    simp only [nbrs, val_bv, e0, e1, e2, e3, e4]
    exact rule_const r h0 h9 (bg t)

set_option maxHeartbeats 20000000 in
/-- Stage 3 is the plane ON except the plus of arm 1, for both rules. The rules differ only in
    bit 8, a cell OFF with all four neighbours ON. Before stage 3 that happens at the centre
    alone, so their stage 2 differs there, and no later step reads bit 8. -/
theorem stage3 (r : Nat) (hr : r = 245 ∨ r = 501) (x y : Int) :
    stage r 3 x y = !offA 1 x y := by
  obtain ⟨h0, -, -, -, -, -, -, -, h9⟩ := bits r hr
  by_cases hw : -3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3
  · obtain ⟨w1, w2, w3, w4⟩ := hw
    have ex : x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    have ey : y = -3 ∨ y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
    rcases hr with rfl | rfl <;>
      rcases ex with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases ey with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  · have hoff : offA 1 x y = false := by
      rcases (show x < -3 ∨ 3 < x ∨ y < -3 ∨ 3 < y by omega) with h | h | h | h <;>
        simp (disch := omega) only [offA, absI_pos, absI_neg, leb_t, leb_f,
          Bool.and_true, Bool.false_and, Bool.and_false, Bool.or_false]
    calc stage r 3 x y = bg 3 := far_bg r h0 h9 3 x y (by omega)
      _ = !false := rfl
      _ = !offA 1 x y := by rw [hoff]

set_option maxHeartbeats 40000000 in
theorem odd_pt (r k : Nat) (hr : r = 245 ∨ r = 501) (hk : 4 ≤ k) (x y : Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    step r (fun x y => !offA k x y) x y = onT k x y := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h9⟩ := bits r hr
  have cx : x = 0 ∨ x = 1 ∨ x = 2 ∨ (3 ≤ x ∧ x ≤ (k : Int) - 2) ∨ x = (k : Int) - 1 ∨
      x = (k : Int) ∨ x = (k : Int) + 1 ∨ (k : Int) + 2 ≤ x := by omega
  have cy : y = 0 ∨ y = 1 ∨ y = 2 ∨ (3 ≤ y ∧ y ≤ (k : Int) - 2) ∨ y = (k : Int) - 1 ∨
      y = (k : Int) ∨ y = (k : Int) + 1 ∨ (k : Int) + 2 ≤ y := by omega
  rcases cx with cx | cx | cx | cx | cx | cx | cx | cx <;>
  rcases cy with cy | cy | cy | cy | cy | cy | cy | cy <;>
  simp (disch := omega) only [step, nbrs, val_bv, offA, onT, absI_pos, absI_neg, leb_t, leb_f,
    bv_t, bv_f, Bool.true_and, Bool.and_true, Bool.and_false,
    Bool.or_true, Bool.or_false, Bool.not_true, Bool.not_false,
    Nat.reduceAdd, Nat.reduceMul, h0, h4, h5, h6, h7, h9] <;>
  (exfalso; omega)

set_option maxHeartbeats 40000000 in
theorem even_pt (r k : Nat) (hr : r = 245 ∨ r = 501) (hk : 4 ≤ k) (x y : Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    step r (onT k) x y = !offA (k + 1) x y := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h9⟩ := bits r hr
  have cx : x = 0 ∨ x = 1 ∨ x = 2 ∨ (3 ≤ x ∧ x ≤ (k : Int) - 2) ∨ x = (k : Int) - 1 ∨
      x = (k : Int) ∨ x = (k : Int) + 1 ∨ x = (k : Int) + 2 ∨ (k : Int) + 3 ≤ x := by omega
  have cy : y = 0 ∨ y = 1 ∨ y = 2 ∨ (3 ≤ y ∧ y ≤ (k : Int) - 2) ∨ y = (k : Int) - 1 ∨
      y = (k : Int) ∨ y = (k : Int) + 1 ∨ y = (k : Int) + 2 ∨ (k : Int) + 3 ≤ y := by omega
  rcases cx with cx | cx | cx | cx | cx | cx | cx | cx | cx <;>
  rcases cy with cy | cy | cy | cy | cy | cy | cy | cy | cy <;>
  simp (disch := omega) only [step, nbrs, val_bv, offA, onT, absI_pos, absI_neg, leb_t, leb_f,
    bv_t, bv_f, Bool.and_true, Bool.and_false,
    Bool.or_true, Bool.or_false, Bool.not_true, Bool.not_false,
    Nat.reduceAdd, Nat.reduceMul, h0, h2, h3, h4, h5, h7, h9] <;>
  (exfalso; omega)

set_option maxHeartbeats 40000000 in
theorem odd_small (r k : Nat) (hr : r = 245 ∨ r = 501) (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    step r (fun x y => !offA k x y) x y = onT k x y := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h9⟩ := bits r hr
  by_cases hw : x ≤ 5 ∧ y ≤ 5
  · obtain ⟨hx5, hy5⟩ := hw
    have ex : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
    have ey : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 := by omega
    have ek : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hr with rfl | rfl <;> rcases ek with rfl | rfl | rfl <;>
      rcases ex with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases ey with rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  · rcases (show 6 ≤ x ∨ 6 ≤ y by omega) with hf | hf <;>
    simp (disch := omega) only [step, nbrs, val_bv, offA, onT, absI_pos, leb_t,
      leb_f, bv_t, Bool.and_true, Bool.false_and, Bool.and_false,
      Bool.or_false, Bool.not_false, Nat.reduceAdd, Nat.reduceMul, h9]

set_option maxHeartbeats 40000000 in
theorem even_small (r k : Nat) (hr : r = 245 ∨ r = 501) (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    step r (onT k) x y = !offA (k + 1) x y := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h9⟩ := bits r hr
  by_cases hw : x ≤ 5 ∧ y ≤ 5
  · obtain ⟨hx5, hy5⟩ := hw
    have ex : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
    have ey : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 := by omega
    have ek : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hr with rfl | rfl <;> rcases ek with rfl | rfl | rfl <;>
      rcases ex with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases ey with rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  · rcases (show 6 ≤ x ∨ 6 ≤ y by omega) with hf | hf <;>
    simp (disch := omega) only [step, nbrs, val_bv, offA, onT, absI_pos, leb_t,
      leb_f, bv_f, Bool.and_true, Bool.false_and, Bool.and_false,
      Bool.or_false, Bool.not_false, Nat.reduceAdd, Nat.reduceMul, h0]

/-- One step takes the plane with the holes `offA k` to the thick plus `onT k`. -/
theorem odd_step (r k : Nat) (hr : r = 245 ∨ r = 501) (hk : 1 ≤ k) :
    step r (fun x y => !offA k x y) = onT k := by
  refine glue _ _ ?_ ?_ ?_ ?_ ?_
  · exact step_symx r (fun x y => !offA k x y) (fun x y => noff_symx k x y)
  · exact step_symy r (fun x y => !offA k x y) (fun x y => noff_symy k x y)
  · exact onT_symx k
  · exact onT_symy k
  · intro x y hx hy
    by_cases h4 : 4 ≤ k
    · exact odd_pt r k hr h4 x y hx hy
    · exact odd_small r k hr hk (by omega) x y hx hy

/-- One more step takes the thick plus `onT k` to the holes `offA (k + 1)`. -/
theorem even_step (r k : Nat) (hr : r = 245 ∨ r = 501) (hk : 1 ≤ k) :
    step r (onT k) = fun x y => !offA (k + 1) x y := by
  refine glue _ _ ?_ ?_ ?_ ?_ ?_
  · exact step_symx r (onT k) (onT_symx k)
  · exact step_symy r (onT k) (onT_symy k)
  · exact fun x y => noff_symx (k + 1) x y
  · exact fun x y => noff_symy (k + 1) x y
  · intro x y hx hy
    by_cases h4 : 4 ≤ k
    · exact even_pt r k hr h4 x y hx hy
    · exact even_small r k hr hk (by omega) x y hx hy

/-- Stage 2m + 3 is the plane ON except the holes `offA (m + 1)`. -/
theorem stage_odd (r : Nat) (hr : r = 245 ∨ r = 501) (m : Nat) :
    stage r (2 * m + 3) = fun x y => !offA (m + 1) x y := by
  induction m with
  | zero =>
    funext x y
    exact stage3 r hr x y
  | succ m ih =>
    rw [show 2 * (m + 1) + 3 = 2 * m + 3 + 1 + 1 by omega]
    show step r (step r (stage r (2 * m + 3))) = fun x y => !offA (m + 1 + 1) x y
    rw [ih, odd_step r (m + 1) hr (by omega), even_step r (m + 1) hr (by omega)]

theorem val_of_true (c : Cells) (x y : Int) (h : c x y = true) : val c x y = 1 := by
  simp only [val_bv, h, bv_t]

theorem val_of_false (c : Cells) (x y : Int) (h : c x y = false) : val c x y = 0 := by
  simp only [val_bv, h, bv_f]

theorem val_not (b : Cells) (x y : Int) : val (fun x y => !b x y) x y + val b x y = 1 := by
  show bv (!b x y) + bv (b x y) = 1
  cases h : b x y <;> rfl

theorem sum_pair (f g : Nat → Nat) (c : Nat) (h : ∀ j, f j + g j = c) (n : Nat) :
    sumRange f n + sumRange g n = n * c := by
  induction n with
  | zero =>
    show 0 + 0 = 0 * c
    omega
  | succ n ih =>
    have hn := h n
    have e := Nat.add_mul n 1 c
    show sumRange f n + f n + (sumRange g n + g n) = (n + 1) * c
    omega

theorem seg (g : Nat → Nat) (a c m : Nat) (h : ∀ j, a ≤ j → j < a + m → g j = c) :
    sumRange g (a + m) = sumRange g a + m * c := by
  induction m with
  | zero =>
    show sumRange g a = sumRange g a + 0 * c
    omega
  | succ m ih =>
    have ih' := ih (fun j h1 h2 => h j h1 (by omega))
    have hm := h (a + m) (by omega) (by omega)
    have e := Nat.add_mul m 1 c
    show sumRange g (a + m) + g (a + m) = sumRange g a + (m + 1) * c
    omega

theorem seg2 (g : Nat → Nat) (a b c : Nat) (hab : a ≤ b)
    (h : ∀ j, a ≤ j → j < b → g j = c) :
    sumRange g b = sumRange g a + (b - a) * c := by
  have e := seg g a c (b - a) (fun j h1 h2 => h j h1 (by omega))
  rw [show a + (b - a) = b by omega] at e
  exact e

theorem one_row (g : Nat → Nat) (a b c : Nat) (hab : b = a + 1) (h : g a = c) :
    sumRange g b = sumRange g a + c := by
  subst hab
  show sumRange g a + g a = sumRange g a + c
  rw [h]

theorem gap (g : Nat → Nat) (a L b : Nat)
    (h1 : ∀ j, j < a → g j = 0)
    (h2 : ∀ j, a ≤ j → j < a + L → g j = 1)
    (h3 : ∀ j, a + L ≤ j → j < a + L + b → g j = 0) :
    sumRange g (a + L + b) = L := by
  have e1 := Semagram.CA.winSumConst g 0 a h1
  have e2 := seg2 g a (a + L) 1 (by omega) h2
  have e3 := seg2 g (a + L) (a + L + b) 0 (by omega) h3
  omega

theorem rowOff (b : Cells) (x : Int) (s h : Nat) (hh : h ≤ s)
    (hin : ∀ y : Int, -(h : Int) ≤ y → y ≤ (h : Int) → b x y = true)
    (hout : ∀ y : Int, y < -(h : Int) ∨ (h : Int) < y → b x y = false) :
    sumRange (fun j => val b x ((j : Int) - (s : Int))) (2 * s + 1) = 2 * h + 1 := by
  have hg := gap (fun j => val b x ((j : Int) - (s : Int))) (s - h) (2 * h + 1) (s - h)
    (fun j hj => val_of_false b x ((j : Int) - (s : Int)) (hout _ (by omega)))
    (fun j hj1 hj2 => val_of_true b x ((j : Int) - (s : Int)) (hin _ (by omega) (by omega)))
    (fun j hj1 hj2 => val_of_false b x ((j : Int) - (s : Int)) (hout _ (by omega)))
  rw [show s - h + (2 * h + 1) + (s - h) = 2 * s + 1 by omega] at hg
  exact hg

theorem rowEmpty (b : Cells) (x : Int) (s : Nat) (hout : ∀ y, b x y = false) :
    sumRange (fun j => val b x ((j : Int) - (s : Int))) (2 * s + 1) = 0 := by
  have e := Semagram.CA.winSumConst (fun j => val b x ((j : Int) - (s : Int))) 0 (2 * s + 1)
    (fun j _ => val_of_false b x _ (hout _))
  omega

set_option maxHeartbeats 20000000 in
theorem offA_on (k : Nat) (hk : 3 ≤ k) (x y : Int)
    (h : (y = 0 ∧ -(k : Int) ≤ x ∧ x ≤ (k : Int)) ∨ (x = 0 ∧ -(k : Int) ≤ y ∧ y ≤ (k : Int)) ∨
      ((x = 1 ∨ x = -1) ∧ (y = 1 ∨ y = -1))) :
    offA k x y = true := by
  have cx : x ≤ -(k : Int) - 1 ∨ (-(k : Int) ≤ x ∧ x ≤ -2) ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨
      (2 ≤ x ∧ x ≤ (k : Int)) ∨ (k : Int) + 1 ≤ x := by omega
  have cy : y ≤ -(k : Int) - 1 ∨ (-(k : Int) ≤ y ∧ y ≤ -2) ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨
      (2 ≤ y ∧ y ≤ (k : Int)) ∨ (k : Int) + 1 ≤ y := by omega
  rcases cx with cx | cx | cx | cx | cx | cx | cx <;>
  rcases cy with cy | cy | cy | cy | cy | cy | cy <;>
  simp (disch := omega) only [offA, absI_pos, absI_neg, leb_t, leb_f,
    Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false] <;>
  (exfalso; omega)

set_option maxHeartbeats 20000000 in
theorem offA_off (k : Nat) (hk : 3 ≤ k) (x y : Int)
    (h : ¬ ((y = 0 ∧ -(k : Int) ≤ x ∧ x ≤ (k : Int)) ∨ (x = 0 ∧ -(k : Int) ≤ y ∧ y ≤ (k : Int)) ∨
      ((x = 1 ∨ x = -1) ∧ (y = 1 ∨ y = -1)))) :
    offA k x y = false := by
  have cx : x ≤ -(k : Int) - 1 ∨ (-(k : Int) ≤ x ∧ x ≤ -2) ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨
      (2 ≤ x ∧ x ≤ (k : Int)) ∨ (k : Int) + 1 ≤ x := by omega
  have cy : y ≤ -(k : Int) - 1 ∨ (-(k : Int) ≤ y ∧ y ≤ -2) ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨
      (2 ≤ y ∧ y ≤ (k : Int)) ∨ (k : Int) + 1 ≤ y := by omega
  rcases cx with cx | cx | cx | cx | cx | cx | cx <;>
  rcases cy with cy | cy | cy | cy | cy | cy | cy <;>
  simp (disch := omega) only [offA, absI_pos, absI_neg, leb_t, leb_f,
    Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false] <;>
  (exfalso; omega)

def offRow (k s i : Nat) : Nat :=
  sumRange (fun j => val (offA k) ((i : Int) - (s : Int)) ((j : Int) - (s : Int))) (2 * s + 1)

/-- The holes `offA k` in the square |x|, |y| ≤ s. -/
def offCount (k s : Nat) : Nat := sumRange (offRow k s) (2 * s + 1)

theorem rowPair (k s i : Nat) :
    sumRange (fun j => val (fun x y => !offA k x y) ((i : Int) - (s : Int)) ((j : Int) - (s : Int)))
      (2 * s + 1) + offRow k s i = 2 * s + 1 := by
  have e := sum_pair
    (fun j => val (fun x y => !offA k x y) ((i : Int) - (s : Int)) ((j : Int) - (s : Int)))
    (fun j => val (offA k) ((i : Int) - (s : Int)) ((j : Int) - (s : Int))) 1
    (fun j => val_not (offA k) _ _) (2 * s + 1)
  unfold offRow
  omega

/-- Every cell of the window is either ON or a hole. -/
theorem window (k s : Nat) :
    count (fun x y => !offA k x y) s + offCount k s = (2 * s + 1) * (2 * s + 1) := by
  unfold count offCount
  exact sum_pair _ _ (2 * s + 1) (fun i => rowPair k s i) (2 * s + 1)

/-- Once k ≥ 3 and the window holds the whole plus, there are 4k + 5 holes. -/
theorem offCount_eq (k s : Nat) (hk : 3 ≤ k) (hs : k + 1 ≤ s) : offCount k s = 4 * k + 5 := by
  have rE : ∀ i, (i + k < s ∨ s + k < i) → offRow k s i = 0 := by
    intro i hi
    exact rowEmpty (offA k) ((i : Int) - (s : Int)) s
      (fun y => offA_off k hk _ y (by omega))
  have rB : ∀ i, ((s ≤ i + k ∧ i + 2 ≤ s) ∨ (s + 2 ≤ i ∧ i ≤ s + k)) → offRow k s i = 1 := by
    intro i hi
    exact rowOff (offA k) ((i : Int) - (s : Int)) s 0 (by omega)
      (fun y h1 h2 => offA_on k hk _ y (by omega))
      (fun y h => offA_off k hk _ y (by omega))
  have r1 : ∀ i, (i + 1 = s ∨ i = s + 1) → offRow k s i = 3 := by
    intro i hi
    exact rowOff (offA k) ((i : Int) - (s : Int)) s 1 (by omega)
      (fun y h1 h2 => offA_on k hk _ y (by omega))
      (fun y h => offA_off k hk _ y (by omega))
  have r0 : offRow k s s = 2 * k + 1 :=
    rowOff (offA k) ((s : Int) - (s : Int)) s k (by omega)
      (fun y h1 h2 => offA_on k hk _ y (by omega))
      (fun y h => offA_off k hk _ y (by omega))
  have s0 := Semagram.CA.winSumConst (offRow k s) 0 (s - k) (fun i hi => rE i (by omega))
  have s1 := seg2 (offRow k s) (s - k) (s - 1) 1 (by omega) (fun i h1 h2 => rB i (by omega))
  have s2 := one_row (offRow k s) (s - 1) s 3 (by omega) (r1 (s - 1) (by omega))
  have s3 := one_row (offRow k s) s (s + 1) (2 * k + 1) rfl r0
  have s4 := one_row (offRow k s) (s + 1) (s + 2) 3 (by omega) (r1 (s + 1) (by omega))
  have s5 := seg2 (offRow k s) (s + 2) (s + k + 1) 1 (by omega)
    (fun i h1 h2 => rB i (by omega))
  have s6 := seg2 (offRow k s) (s + k + 1) (2 * s + 1) 0 (by omega)
    (fun i h1 h2 => rE i (by omega))
  unfold offCount
  omega

theorem final_arith (W M : Nat)
    (hW : W + (4 * (M + 1) + 5) = (2 * (2 * M + 3) + 1) * (2 * (2 * M + 3) + 1)) :
    W + 6 * (2 * M + 3 + 1) = 4 * ((2 * M + 3 + 1) * (2 * M + 3 + 1)) := by
  simp only [Nat.two_mul, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at hW ⊢
  omega

end Semagram.Automata

/-- OEIS A271005: Rules 245 and 501 have 4*4^n - 6*2^n ON cells at stage 2^n - 1, for n ≥ 3. -/
theorem Semagram.Automata.a271005_conjecture :
    ∀ r : Nat, (r = 245 ∨ r = 501) → ∀ n s : Nat, 3 ≤ n → s + 1 = 2 ^ n →
      Semagram.Automata.count (Semagram.Automata.stage r s) s + 6 * 2 ^ n = 4 * 4 ^ n := by
  intro r hr n s hn hs
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 + 1 := ⟨n - 3, by omega⟩
  have h8 : 2 ^ (m + 1 + 1 + 1) = 2 ^ m * 2 * 2 * 2 := rfl
  have hp : 0 < 2 ^ m := Nat.two_pow_pos m
  obtain ⟨M, rfl⟩ : ∃ M, s = 2 * M + 3 := ⟨4 * 2 ^ m - 2, by omega⟩
  rw [Semagram.Automata.stage_odd r hr M, Semagram.CA.four_pow, ← hs]
  have hw := Semagram.Automata.window (M + 1) (2 * M + 3)
  rw [Semagram.Automata.offCount_eq (M + 1) (2 * M + 3) (by omega) (by omega)] at hw
  exact Semagram.Automata.final_arith _ M hw
