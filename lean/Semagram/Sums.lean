/-
Sums of the first n numbers and of the first n odd numbers, and the bridge between them.
Semagrams: gauss-sum, odd-squares, odds-from-triangles.
-/
namespace Semagram.Sums

/-- `sumTo n = 1 + 2 + ... + n`. -/
def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo n + (n + 1)

/-- `sumOdd n = 1 + 3 + ... + (2n - 1)`, the first `n` odd numbers. -/
def sumOdd : Nat → Nat
  | 0 => 0
  | n + 1 => sumOdd n + (2 * n + 1)

/-- Gauss: two copies of `1 + ... + n`, one turned around, make an `n` by `n + 1` rectangle.
Semagram: gauss-sum. Level: fact. -/
theorem two_mul_sumTo (n : Nat) : 2 * sumTo n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumTo, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at *
    omega

/-- Odd numbers build squares: the `k`-th odd number is an L-shaped layer that turns a
`k` by `k` square into a `k + 1` by `k + 1` one. Semagram: odd-squares. Level: fact. -/
theorem sum_odd_eq_sq (n : Nat) : sumOdd n = n * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumOdd, ih, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega

/-- The bridge: the odd numbers are the triangle numbers taken twice, less the diagonal.
Proved without squares at all, so it gives a second route to `sum_odd_eq_sq` through Gauss.
Semagram: odds-from-triangles. Level: fact. -/
theorem sumOdd_add_self (n : Nat) : sumOdd n + n = 2 * sumTo n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumOdd, sumTo]
    omega

/-- The second route, written out: Gauss plus the bridge give the odd-squares fact. -/
theorem sum_odd_eq_sq' (n : Nat) : sumOdd n = n * n := by
  have h1 := sumOdd_add_self n
  have h2 := two_mul_sumTo n
  simp only [Nat.mul_add, Nat.mul_one] at h2
  omega

end Semagram.Sums
