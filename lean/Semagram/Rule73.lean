/-
Rule 73 fills the square: OEIS A270088 counts the ON cells of Rule 73 at stage 2^n - 1, and Lars
Blomberg conjectured 4*4^n - 4*2^n + 1 for n > 2. The seed dies out by stage 4, and from then on
the whole plane blinks, all OFF at even stages and all ON at odd ones.
Semagram: a270088. Level: fact.

Found by the cycle driver in cycle C008 (role prover, strategy invariant; see cycles/C008.md).
Shelved as Lean accepted it, with docstrings added. The definitions are the C008 formalizer's.
-/
import Semagram.Telescope

namespace Semagram.Rule73

/-- A cell's value as a number: ON is 1, OFF is 0. -/
def bit (b : Bool) : Nat := if b then 1 else 0

/-- Bit v of the rule number `r`. -/
def ruleOn (r v : Nat) : Bool := (r / 2 ^ v) % 2 == 1

/-- Cell (x, y) at stage t of Rule 73 on the infinite plane, from one ON cell at the origin:
    the next value is bit v of 73, where v = own value + 2 * (ON neighbours). -/
def cell : Nat → Int → Int → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | t + 1, x, y =>
    ruleOn 73 (bit (cell t x y)
      + 2 * (bit (cell t (x + 1) y) + bit (cell t (x - 1) y)
        + bit (cell t x (y + 1)) + bit (cell t x (y - 1))))

/-- The ON cells in the square |x|, |y| ≤ s at stage s: the entry's count. -/
def count (s : Nat) : Nat :=
  Semagram.Telescope.sumRange
    (fun i => Semagram.Telescope.sumRange
      (fun j => bit (cell s (Int.ofNat i - Int.ofNat s) (Int.ofNat j - Int.ofNat s))) (2 * s + 1))
    (2 * s + 1)

end Semagram.Rule73

example : Semagram.Rule73.count 0 = 1 := by decide
example : Semagram.Rule73.count 1 = 4 := by decide
example : Semagram.Rule73.count 3 = 40 := by decide
example : Semagram.Rule73.cell 4 0 0 = false := by decide
example : Semagram.Rule73.cell 5 0 0 = true := by decide

namespace Semagram.Rule73

theorem bit_of_true (b : Bool) (hb : b = true) : bit b = 1 := by
  subst hb
  rfl

theorem rule_const (b : Bool) :
    ruleOn 73 (bit b + 2 * (bit b + bit b + bit b + bit b)) = !b := by
  cases b <;> decide

def background : Nat → Bool
  | 0 => false
  | t + 1 => !background t

theorem far_bg : ∀ (t : Nat) (x y : Int),
    ((t : Int) < x + y ∨ (t : Int) < x - y ∨ (t : Int) < y - x ∨ (t : Int) < -x - y) →
    cell t x y = background t
  | 0, x, y, h => by
    have hne : ¬ (x = 0 ∧ y = 0) := by omega
    show decide (x = 0 ∧ y = 0) = false
    exact decide_eq_false hne
  | t + 1, x, y, h => by
    have h0 := far_bg t x y (by omega)
    have h1 := far_bg t (x + 1) y (by omega)
    have h2 := far_bg t (x - 1) y (by omega)
    have h3 := far_bg t x (y + 1) (by omega)
    have h4 := far_bg t x (y - 1) (by omega)
    show ruleOn 73 (bit (cell t x y)
      + 2 * (bit (cell t (x + 1) y) + bit (cell t (x - 1) y)
        + bit (cell t x (y + 1)) + bit (cell t x (y - 1)))) = !background t
    rw [h0, h1, h2, h3, h4]
    exact rule_const (background t)

theorem stage4 (x y : Int) : cell 4 x y = false := by
  by_cases hx : -4 ≤ x ∧ x ≤ 4 ∧ -4 ≤ y ∧ y ≤ 4
  · obtain ⟨h1, h2, h3, h4⟩ := hx
    have ex : x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
      omega
    have ey : y = -4 ∨ y = -3 ∨ y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by
      omega
    rcases ex with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases ey with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  · exact Eq.trans (far_bg 4 x y (by omega)) (by decide)

theorem step_const (t : Nat) (b : Bool) (h : ∀ x y, cell t x y = b) (x y : Int) :
    cell (t + 1) x y = !b := by
  show ruleOn 73 (bit (cell t x y)
    + 2 * (bit (cell t (x + 1) y) + bit (cell t (x - 1) y)
      + bit (cell t x (y + 1)) + bit (cell t x (y - 1)))) = !b
  rw [h x y, h (x + 1) y, h (x - 1) y, h x (y + 1), h x (y - 1)]
  exact rule_const b

theorem late : ∀ k : Nat,
    (∀ x y, cell (2 * k + 4) x y = false) ∧ (∀ x y, cell (2 * k + 5) x y = true)
  | 0 => by
    have h4 : ∀ x y, cell 4 x y = false := stage4
    exact ⟨h4, fun x y => step_const 4 false h4 x y⟩
  | k + 1 => by
    obtain ⟨_, ho⟩ := late k
    have he : ∀ x y, cell (2 * (k + 1) + 4) x y = false := by
      intro x y
      rw [show 2 * (k + 1) + 4 = (2 * k + 5) + 1 by omega]
      exact step_const _ true ho x y
    refine ⟨he, fun x y => ?_⟩
    rw [show 2 * (k + 1) + 5 = (2 * (k + 1) + 4) + 1 by omega]
    exact step_const _ false he x y

theorem sumRange_const (f : Nat → Nat) (c n : Nat) (h : ∀ i, f i = c) :
    Semagram.Telescope.sumRange f n = n * c := by
  induction n with
  | zero => exact (Nat.zero_mul c).symm
  | succ k ih =>
    show Semagram.Telescope.sumRange f k + f k = (k + 1) * c
    rw [ih, h k, Nat.add_mul, Nat.one_mul]

theorem count_full (s : Nat) (h : ∀ x y, cell s x y = true) :
    count s = (2 * s + 1) * (2 * s + 1) := by
  unfold count
  apply sumRange_const
  intro i
  refine Eq.trans ?_ (Nat.mul_one (2 * s + 1))
  apply sumRange_const
  intro j
  exact bit_of_true _ (h _ _)

theorem four_pow (n : Nat) : 4 ^ n = 2 ^ n * 2 ^ n := Nat.mul_pow 2 2 n

theorem arith (s : Nat) :
    (2 * s + 1) * (2 * s + 1) + 4 * (s + 1) = 4 * ((s + 1) * (s + 1)) + 1 := by
  have e1 : (2 * s + 1) * (2 * s + 1) = 4 * (s * s) + 4 * s + 1 := by
    rw [Nat.add_mul (2 * s) 1 (2 * s + 1), Nat.mul_add (2 * s) (2 * s) 1,
      Nat.mul_add 1 (2 * s) 1, Nat.mul_assoc 2 s (2 * s), Nat.mul_left_comm s 2 s] <;> omega
  have e2 : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by
    rw [Nat.add_mul s 1 (s + 1), Nat.mul_add s s 1, Nat.mul_add 1 s 1] <;> omega
  omega

theorem count_eq :
    ∀ n s : Nat, 3 ≤ n → s + 1 = 2 ^ n → Semagram.Rule73.count s + 4 * 2 ^ n = 4 * 4 ^ n + 1 := by
  intro n s hn hs
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 + 1 := ⟨n - 3, by omega⟩
  have h8 : 2 ^ (m + 1 + 1 + 1) = 2 ^ m * 2 * 2 * 2 := rfl
  have hs' : s + 1 = 2 ^ m * 2 * 2 * 2 := hs.trans h8
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hk : s = 2 * (4 * 2 ^ m - 3) + 5 := by omega
  have hfull : ∀ x y, cell s x y = true := by
    rw [hk]
    exact (late _).2
  rw [count_full s hfull, four_pow, ← hs]
  exact arith s

end Semagram.Rule73
