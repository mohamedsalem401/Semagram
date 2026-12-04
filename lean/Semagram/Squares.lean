/-
The sum of squares: 6 (1^2 + 2^2 + ... + n^2) = n (n + 1) (2n + 1).
Semagram: sum-of-squares. Level: fact.

Proved three ways by the swarm in cycle C002 (role prover; strategies induction, telescoping and
bridge; see cycles/C002.md). All three prove the same pinned statement. Each route is a method:
grow the box one step, telescope a gap, or add two library facts together.
-/
import Semagram.Sums
import Semagram.Telescope

namespace Semagram.Squares

open Semagram.Sums Semagram.Telescope

/-- The box `k` by `k + 1` by `2k + 1` grows by six layers of `(k + 1)^2` cubes when `k` goes up
by one. Semagram: sum-of-squares. Level: fact. -/
theorem box_step (k : Nat) :
    (k + 1) * (k + 1 + 1) * (2 * (k + 1) + 1)
      = k * (k + 1) * (2 * k + 1) + 6 * ((k + 1) * (k + 1)) := by
  simp only [Nat.two_mul, Nat.mul_two, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega

/-- Six pyramids of squares hold as many cubes as an `n` by `n + 1` by `2n + 1` box, by growing
the box one size at a time. Semagram: sum-of-squares. Level: fact. -/
theorem six_mul_sum_squares (n : Nat) :
    6 * sumRange (fun i => (i + 1) * (i + 1)) n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    have h := box_step k
    show 6 * (sumRange (fun i => (i + 1) * (i + 1)) k + (k + 1) * (k + 1))
      = (k + 1) * (k + 1 + 1) * (2 * (k + 1) + 1)
    omega

/-- The same fact by telescoping `g(k) = k (k + 1) (2k + 1)`, whose gaps are `6 (k + 1)^2`.
Semagram: sum-of-squares. Level: fact. -/
theorem six_mul_sum_squares_by_telescope (n : Nat) :
    6 * sumRange (fun i => (i + 1) * (i + 1)) n = n * (n + 1) * (2 * n + 1) := by
  have mono : ∀ i, i * (i + 1) * (2 * i + 1) ≤ (i + 1) * (i + 1 + 1) * (2 * (i + 1) + 1) :=
    fun i => by have := box_step i; omega
  have h := sumRange_sub (fun i => i * (i + 1) * (2 * i + 1)) mono n
  have e : (fun i => 6 * ((i + 1) * (i + 1)))
      = (fun i => (i + 1) * (i + 1 + 1) * (2 * (i + 1) + 1) - i * (i + 1) * (2 * i + 1)) :=
    funext fun i => by have := box_step i; omega
  rw [← sumRange_mul]
  show sumRange (fun i => 6 * ((i + 1) * (i + 1))) n = _
  rw [e, h]
  simp

/-- The shell that turns an `i` cube into an `i + 1` cube, plus `3 (i + 1)`, is three
`(i + 1)` by `(i + 1)` squares and one more cube. Semagram: sum-of-squares. Level: fact. -/
theorem cube_gap (i : Nat) :
    (i + 1) * (i + 1) * (i + 1) - i * i * i + 3 * (i + 1) = 3 * ((i + 1) * (i + 1)) + 1 := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega

/-- The same fact as a bridge: telescope the cubes, then add Gauss's sum.
Semagram: sum-of-squares. Level: fact. -/
theorem six_mul_sum_squares_by_cubes (n : Nat) :
    6 * sumRange (fun i => (i + 1) * (i + 1)) n = n * (n + 1) * (2 * n + 1) := by
  -- The cube shells telescope to n^3.
  have mono : ∀ i, i * i * i ≤ (i + 1) * (i + 1) * (i + 1) := fun i =>
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ i) (Nat.le_succ i)) (Nat.le_succ i)
  have h := sumRange_sub (fun i => i * i * i) mono n
  -- Gauss: 2 (1 + ... + n) = n (n + 1).
  have g := two_mul_sumTo n
  simp only [Nat.mul_add, Nat.mul_one] at g
  -- Sum the shell identity over i < n, then split the sums apart.
  have key :
      sumRange (fun i => ((i + 1) * (i + 1) * (i + 1) - i * i * i) + 3 * (i + 1)) n
        = sumRange (fun i => 3 * ((i + 1) * (i + 1)) + 1) n :=
    congrArg (fun f => sumRange f n) (funext fun i => cube_gap i)
  have a1 := sumRange_add (fun i => (i + 1) * (i + 1) * (i + 1) - i * i * i)
    (fun i => 3 * (i + 1)) n
  have a2 := sumRange_add (fun i => 3 * ((i + 1) * (i + 1))) (fun _ => 1) n
  have m1 := sumRange_mul 3 (fun i => i + 1) n
  have m2 := sumRange_mul 3 (fun i => (i + 1) * (i + 1)) n
  have t := sumRange_succ_eq_sumTo n
  have o := sumRange_one n
  -- Count the box: n (n + 1) (2n + 1) = 2n^3 + 3n^2 + n.
  have p : n * (n + 1) * (2 * n + 1) = n * n * n + n * n * n + 3 * (n * n) + n := by
    simp only [Nat.two_mul, Nat.mul_add, Nat.add_mul, Nat.mul_one]
    omega
  rw [p]
  omega

end Semagram.Squares
