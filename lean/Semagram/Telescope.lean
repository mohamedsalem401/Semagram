/-
Telescoping: a sum of differences collapses to last minus first.
Semagram: telescoping. Level: method — it proves `sum_odd_eq_sq` a third way below.
-/
import Semagram.Sums

namespace Semagram.Telescope

/-- `sumRange f n = f 0 + f 1 + ... + f (n - 1)`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

/-- A sequence that never goes down never ends below where it started. -/
theorem le_of_mono (g : Nat → Nat) (mono : ∀ i, g i ≤ g (i + 1)) : ∀ n, g 0 ≤ g n
  | 0 => Nat.le_refl _
  | n + 1 => Nat.le_trans (le_of_mono g mono n) (mono n)

/-- Telescoping on the naturals. Subtraction on `Nat` stops at zero, so `g` must not go down;
with that, every middle term cancels and only `g n - g 0` is left. -/
theorem sumRange_sub (g : Nat → Nat) (mono : ∀ i, g i ≤ g (i + 1)) (n : Nat) :
    sumRange (fun i => g (i + 1) - g i) n = g n - g 0 := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih]
    have h1 := mono k
    have h2 := le_of_mono g mono k
    omega

/-- The odd numbers as a `sumRange`: the same sum as `Sums.sumOdd`, written with the tool. -/
theorem sumOdd_eq_sumRange (n : Nat) :
    Sums.sumOdd n = sumRange (fun i => 2 * i + 1) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [Sums.sumOdd, sumRange, ih]

/-- Each odd number is the gap between neighbouring squares. -/
theorem odd_eq_sq_gap (i : Nat) : 2 * i + 1 = (i + 1) * (i + 1) - i * i := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega

/-- The third route to odd squares: write each odd number as a gap between squares, then
telescope. No induction on the statement itself; the method does the work. -/
theorem sum_odd_eq_sq_by_telescope (n : Nat) : Sums.sumOdd n = n * n := by
  have mono : ∀ i, i * i ≤ (i + 1) * (i + 1) := fun i =>
    Nat.mul_le_mul (Nat.le_succ i) (Nat.le_succ i)
  have h := sumRange_sub (fun i => i * i) mono n
  rw [sumOdd_eq_sumRange]
  have funext_gap : (fun i => 2 * i + 1) = (fun i => (i + 1) * (i + 1) - i * i) :=
    funext odd_eq_sq_gap
  rw [funext_gap, h]
  simp

/-! Linearity: tools for moving sums apart and constants out. Found by the swarm in cycle C002
(prover, bridge strategy), where they let two library facts be added together. Level: tool. -/

/-- A sum of two rows is the sum of the rows added. -/
theorem sumRange_add (f g : Nat → Nat) (n : Nat) :
    sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih]
    omega

/-- A constant factor comes out of the sum. -/
theorem sumRange_mul (c : Nat) (f : Nat → Nat) (n : Nat) :
    sumRange (fun i => c * f i) n = c * sumRange f n := by
  induction n with
  | zero => simp only [sumRange, Nat.mul_zero]
  | succ k ih => simp only [sumRange, ih, Nat.mul_add]

/-- Adding `1` n times gives `n`. -/
theorem sumRange_one (n : Nat) : sumRange (fun _ => 1) n = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRange, ih]

/-- `1 + 2 + ... + n`, written with `sumRange`, is the triangle number `sumTo n`. -/
theorem sumRange_succ_eq_sumTo (n : Nat) : sumRange (fun i => i + 1) n = Sums.sumTo n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRange, Sums.sumTo, ih]

end Semagram.Telescope
