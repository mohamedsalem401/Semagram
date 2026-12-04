/-
Sums of fourth powers, and binomial coefficients with Pascal's rule and the hockey stick.
Semagrams: sum-of-fourth-powers, pascal, hockey-stick. Level: fact, tool, method.
-/
import Semagram.Telescope

namespace Semagram.Powers

open Semagram.Sums Semagram.Telescope

/-- The right side `3 k^2 (k + 1)^2 (2k + 1)` grows, from `k` to `k + 1`, by `30 (k + 1)^4` plus
the growth of `k (k + 1) (2k + 1)`. -/
theorem fourth_gap (k : Nat) :
    3 * ((k + 1) * (k + 1)) * ((k + 1 + 1) * (k + 1 + 1)) * (2 * (k + 1) + 1) + k * (k + 1) * (2 * k + 1)
      = 3 * (k * k) * ((k + 1) * (k + 1)) * (2 * k + 1) + 30 * (k + 1) ^ 4
        + (k + 1) * (k + 1 + 1) * (2 * (k + 1) + 1) := by
  grind

/-- Faulhaber for fourth powers, written without division or subtraction:
`30 (1^4 + ... + n^4) + n (n + 1)(2n + 1) = 3 n^2 (n + 1)^2 (2n + 1)`. -/
theorem thirty_mul_sum_fourth (n : Nat) :
    30 * sumRange (fun i => (i + 1) ^ 4) n + n * (n + 1) * (2 * n + 1)
      = 3 * (n * n) * ((n + 1) * (n + 1)) * (2 * n + 1) := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    have h := fourth_gap k
    show 30 * (sumRange (fun i => (i + 1) ^ 4) k + (k + 1) ^ 4) + (k + 1) * (k + 1 + 1) * (2 * (k + 1) + 1)
      = 3 * ((k + 1) * (k + 1)) * ((k + 1 + 1) * (k + 1 + 1)) * (2 * (k + 1) + 1)
    omega

/-- `choose n k`: the ways to pick `k` things out of `n`, defined by Pascal's rule. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- There is one way to pick nothing. -/
theorem choose_zero_right : ∀ n, choose n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

/-- Pascal's rule: a pick of `k + 1` from `n + 1` things either takes the last thing or not. -/
theorem pascal (n k : Nat) : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

/-- There is no way to pick more things than there are. -/
theorem choose_eq_zero_of_lt : ∀ (n k : Nat), n < k → choose n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    rw [pascal, choose_eq_zero_of_lt n k (by omega), choose_eq_zero_of_lt n (k + 1) (by omega)]

/-- The hockey stick: walking down a diagonal of Pascal's triangle and adding up gives the entry
just past the end: `choose 0 k + ... + choose (n - 1) k = choose n (k + 1)`. -/
theorem hockey_stick (k n : Nat) : sumRange (fun i => choose i k) n = choose n (k + 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    show sumRange (fun i => choose i k) m + choose m k = choose (m + 1) (k + 1)
    rw [ih, pascal]
    omega

/-- Picking two from `n + 1` is Gauss's triangle: `2 choose (n + 1) 2 = n (n + 1)`. -/
theorem two_mul_choose_two (n : Nat) : 2 * choose (n + 1) 2 = n * (n + 1) := by
  have h1 : ∀ m, choose m 1 = m := by
    intro m
    induction m with
    | zero => rfl
    | succ j ih => rw [pascal, ih, choose_zero_right]; omega
  induction n with
  | zero => rfl
  | succ j ih =>
    rw [pascal, h1, Nat.mul_add, ih]
    grind

end Semagram.Powers
