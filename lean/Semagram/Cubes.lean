/-
Nicomachus's theorem: 1^3 + 2^3 + ... + n^3 = (1 + 2 + ... + n)^2.
Semagram: cubes-from-triangles. Level: fact.

Found by the swarm in cycle C001 (role prover, strategy telescope; see cycles/C001.md) and
shelved unchanged after Lean accepted it. It is the second fact the telescoping method proves,
which is what earns telescoping its `method` level (docs/library.md).
-/
import Semagram.Sums
import Semagram.Telescope

namespace Semagram.Cubes

open Semagram.Sums Semagram.Telescope

/-- Going from triangle `i` to triangle `i + 1`, the square of the triangle grows by `(i + 1)^3`. -/
theorem sq_sumTo_gap (i : Nat) :
    sumTo (i + 1) * sumTo (i + 1) = sumTo i * sumTo i + (i + 1) * (i + 1) * (i + 1) := by
  have h := two_mul_sumTo i
  simp only [sumTo]
  generalize sumTo i = S at h ⊢
  simp only [Nat.mul_add, Nat.mul_one] at h
  have h' : S + S = i * i + i := by omega
  have h5 : (S + S) * i = (i * i + i) * i := by rw [h']
  simp only [Nat.add_mul] at h5
  have c : i * S = S * i := Nat.mul_comm i S
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega

/-- Nicomachus: `1^3 + 2^3 + ... + n^3 = (1 + 2 + ... + n)^2`, by telescoping `g(k) = (sumTo k)^2`. -/
theorem sum_cubes_eq_sq_sumTo (n : Nat) :
    sumRange (fun i => (i + 1) * (i + 1) * (i + 1)) n = sumTo n * sumTo n := by
  have mono : ∀ i, sumTo i * sumTo i ≤ sumTo (i + 1) * sumTo (i + 1) := fun i => by
    rw [sq_sumTo_gap]; exact Nat.le_add_right _ _
  have h := sumRange_sub (fun i => sumTo i * sumTo i) mono n
  have e : (fun i => (i + 1) * (i + 1) * (i + 1))
      = (fun i => sumTo (i + 1) * sumTo (i + 1) - sumTo i * sumTo i) :=
    funext fun i => by rw [sq_sumTo_gap]; omega
  rw [e, h]
  simp [sumTo]

end Semagram.Cubes
