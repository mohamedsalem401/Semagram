/-
The multiplication table, cut into L's: the n by n table sums to (1 + ... + n)^2, its k-th
L-shaped layer sums to k^3, and the L's for k = 1..n tile the table.
Semagram: cubes-times-table. Level: fact.

Found by the cycle driver: cycle C004 proved the first two parts, and its critic asked for the
tiling, which cycle C005 proved (role prover, strategy induction; see cycles/C005.md). Shelved as
Lean accepted it, with docstrings added. The definitions are the C005 formalizer's.
-/
import Semagram.Sums
import Semagram.Telescope

namespace Semagram.Table
open Semagram.Telescope
open Semagram.Sums

/-- The n by n multiplication table: cell (i, j) holds i * j for 1 ≤ i, j ≤ n. -/
def table (n : Nat) : Nat :=
  sumRange (fun i => sumRange (fun j => (i + 1) * (j + 1)) n) n

/-- The cells of the n by n table whose larger coordinate is k, added up (the k-th L). -/
def layer (n k : Nat) : Nat :=
  sumRange (fun i => sumRange (fun j =>
    if max (i + 1) (j + 1) = k then (i + 1) * (j + 1) else 0) n) n

/-- Row k plus column k of the k by k corner. It never tests `max`.
    The corner cell (k, k) is counted in both, so it is counted twice. -/
def rowCol (k : Nat) : Nat :=
  sumRange (fun j => k * (j + 1)) k + sumRange (fun i => (i + 1) * k) k

/-! Generic tools: equal terms give equal sums; zero terms give zero. -/

/-- Equal terms give equal sums. -/
theorem sumRange_congr (f g : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    show sumRange f m + f m = sumRange g m + g m
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

/-- Zero terms give a zero sum. -/
theorem sumRange_zero_of (f : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i = 0) :
    sumRange f n = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    show sumRange f m + f m = 0
    rw [ih (fun i hi => h i (by omega)), h m (by omega), Nat.add_zero]

/-- One cell of the k-th L (helper; `layer n k` is the sum of these over the n by n grid). -/
def cell (k i j : Nat) : Nat :=
  if max (i + 1) (j + 1) = k then (i + 1) * (j + 1) else 0

theorem cell_zero (k i j : Nat) (h : max (i + 1) (j + 1) ≠ k) : cell k i j = 0 := by
  unfold cell
  rw [ite_eq_right h]

theorem cell_eq (k i j : Nat) (h : max (i + 1) (j + 1) = k) : cell k i j = (i + 1) * (j + 1) := by
  unfold cell
  rw [ite_eq_left h]

/-! (1) The table, row by row (cycle C004, prover-induction). -/

theorem row (c m : Nat) : sumRange (fun j => c * (j + 1)) m = c * sumTo m := by
  induction m with
  | zero => simp only [sumRange, sumTo, Nat.mul_zero]
  | succ t ih =>
    simp only [sumRange, sumTo, ih]
    exact (Nat.mul_add _ _ _).symm

theorem col (c m : Nat) : sumRange (fun i => (i + 1) * c) m = sumTo m * c := by
  induction m with
  | zero => simp only [sumRange, sumTo, Nat.zero_mul]
  | succ t ih =>
    simp only [sumRange, sumTo, ih]
    exact (Nat.add_mul _ _ _).symm

theorem total (n : Nat) :
    sumRange (fun i => sumRange (fun j => (i + 1) * (j + 1)) n) n = sumTo n * sumTo n := by
  simp only [row, col]

theorem table_total (n : Nat) : table n = sumTo n * sumTo n := total n

/-! (2) The k-th L in the k by k corner is k^3 (cycle C004, prover-induction). -/

theorem maxNe (a b c : Nat) (ha : a < c) (hb : b < c) : max a b ≠ c := by
  by_cases h : a ≤ b
  · rw [Nat.max_eq_right h]; omega
  · rw [Nat.max_eq_left (by omega)]; omega

theorem zeros (i m : Nat) (hi : i < m) : ∀ t, t ≤ m →
    sumRange (fun j => if max (i + 1) (j + 1) = m + 1 then (i + 1) * (j + 1) else 0) t = 0 := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have hne : max (i + 1) (t + 1) ≠ m + 1 := maxNe _ _ _ (by omega) (by omega)
    simp only [sumRange]
    rw [ih (by omega), ite_eq_right hne]

theorem shortRow (i m : Nat) (hi : i < m) :
    sumRange (fun j => if max (i + 1) (j + 1) = m + 1 then (i + 1) * (j + 1) else 0) (m + 1)
      = (i + 1) * (m + 1) := by
  have heq : max (i + 1) (m + 1) = m + 1 := Nat.max_eq_right (by omega)
  simp only [sumRange]
  rw [zeros i m hi m (Nat.le_refl m), ite_eq_left heq, Nat.zero_add]

theorem longRow (m : Nat) : ∀ t, t ≤ m + 1 →
    sumRange (fun j => if max (m + 1) (j + 1) = m + 1 then (m + 1) * (j + 1) else 0) t
      = (m + 1) * sumTo t := by
  intro t
  induction t with
  | zero => intro _; simp only [sumRange, sumTo, Nat.mul_zero]
  | succ t ih =>
    intro ht
    have heq : max (m + 1) (t + 1) = m + 1 := Nat.max_eq_left (by omega)
    simp only [sumRange, sumTo]
    rw [ih (by omega), ite_eq_left heq]
    exact (Nat.mul_add _ _ _).symm

theorem shortRows (m : Nat) (F : Nat → Nat) (hF : ∀ i, i < m → F i = (i + 1) * (m + 1)) :
    ∀ t, t ≤ m → sumRange F t = (m + 1) * sumTo t := by
  intro t
  induction t with
  | zero => intro _; simp only [sumRange, sumTo, Nat.mul_zero]
  | succ t ih =>
    intro ht
    simp only [sumRange, sumTo]
    rw [ih (by omega), hF t (by omega), Nat.mul_comm (t + 1) (m + 1)]
    exact (Nat.mul_add _ _ _).symm

theorem sumTo_add_succ (m : Nat) : sumTo m + sumTo (m + 1) = (m + 1) * (m + 1) := by
  have h := two_mul_sumTo m
  simp only [sumTo]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at h ⊢
  omega

theorem layerOf (m : Nat) (F : Nat → Nat)
    (hF : ∀ i, i < m → F i = (i + 1) * (m + 1)) (hm : F m = (m + 1) * sumTo (m + 1)) :
    sumRange F (m + 1) = (m + 1) * (m + 1) * (m + 1) := by
  simp only [sumRange]
  rw [shortRows m F hF m (Nat.le_refl m), hm, ← Nat.mul_add, sumTo_add_succ]
  exact (Nat.mul_assoc _ _ _).symm

theorem corner_cube (k : Nat) :
    sumRange (fun i => sumRange (fun j => if max (i + 1) (j + 1) = k then (i + 1) * (j + 1) else 0) k) k
      = k * k * k := by
  cases k with
  | zero => rfl
  | succ m =>
    exact layerOf m
      (fun i => sumRange (fun j => if max (i + 1) (j + 1) = m + 1 then (i + 1) * (j + 1) else 0) (m + 1))
      (fun i hi => shortRow i m hi) (longRow m (m + 1) (Nat.le_refl _))

theorem layer_cube (k : Nat) : layer k k = k * k * k := corner_cube k

/-! (3) Independent check: L + corner = row k + column k (no `max` on the right). -/

theorem layer_add_corner (k : Nat) : layer k k + k * k = rowCol k := by
  have hr : rowCol k = k * sumTo k + sumTo k * k := by
    unfold rowCol
    rw [row k k, col k k]
  have hc : layer k k = k * k * k := layer_cube k
  have g := two_mul_sumTo k
  have h2 : 2 * (k * sumTo k) = k * (k * (k + 1)) := by
    rw [← g]
    exact Nat.mul_left_comm 2 k (sumTo k)
  rw [hr, hc, Nat.mul_comm (sumTo k) k, Nat.mul_assoc k k k]
  simp only [Nat.mul_add, Nat.mul_one] at h2
  omega

/-! (4) The k-th L inside a bigger table is the same L: the new row and column miss it. -/

theorem layer_succ (m k : Nat) (hk : k ≤ m) : layer (m + 1) k = layer m k := by
  show sumRange (fun i => sumRange (fun j => cell k i j) (m + 1)) m
        + sumRange (fun j => cell k m j) (m + 1)
      = sumRange (fun i => sumRange (fun j => cell k i j) m) m
  have hrow : sumRange (fun j => cell k m j) (m + 1) = 0 :=
    sumRange_zero_of (fun j => cell k m j) (m + 1)
      (fun j _ => cell_zero k m j (by omega))
  have hrest : sumRange (fun i => sumRange (fun j => cell k i j) (m + 1)) m
      = sumRange (fun i => sumRange (fun j => cell k i j) m) m :=
    sumRange_congr (fun i => sumRange (fun j => cell k i j) (m + 1))
      (fun i => sumRange (fun j => cell k i j) m) m (fun i _ => by
        show sumRange (fun j => cell k i j) m + cell k i m = sumRange (fun j => cell k i j) m
        rw [cell_zero k i m (by omega), Nat.add_zero])
  rw [hrow, hrest, Nat.add_zero]

theorem layer_stable (k : Nat) : ∀ n, k ≤ n → layer n k = layer k k := by
  intro n
  induction n with
  | zero =>
    intro h
    have hk : k = 0 := by omega
    subst hk
    rfl
  | succ m ih =>
    intro h
    by_cases hkm : k ≤ m
    · rw [layer_succ m k hkm, ih hkm]
    · have hk : k = m + 1 := by omega
      subst hk
      rfl

/-! (5) The partition: growing the table by one row and one column adds exactly the next L. -/

theorem layer_top (n : Nat) :
    layer (n + 1) (n + 1)
      = sumRange (fun i => (i + 1) * (n + 1)) n + sumRange (fun j => (n + 1) * (j + 1)) (n + 1) := by
  show sumRange (fun i => sumRange (fun j => cell (n + 1) i j) (n + 1)) n
        + sumRange (fun j => cell (n + 1) n j) (n + 1) = _
  have h1 : sumRange (fun i => sumRange (fun j => cell (n + 1) i j) (n + 1)) n
      = sumRange (fun i => (i + 1) * (n + 1)) n :=
    sumRange_congr (fun i => sumRange (fun j => cell (n + 1) i j) (n + 1))
      (fun i => (i + 1) * (n + 1)) n (fun i hi => by
        show sumRange (fun j => cell (n + 1) i j) n + cell (n + 1) i n = (i + 1) * (n + 1)
        have hz : sumRange (fun j => cell (n + 1) i j) n = 0 :=
          sumRange_zero_of (fun j => cell (n + 1) i j) n
            (fun j hj => cell_zero (n + 1) i j (by omega))
        rw [hz, cell_eq (n + 1) i n (by omega), Nat.zero_add])
  have h2 : sumRange (fun j => cell (n + 1) n j) (n + 1)
      = sumRange (fun j => (n + 1) * (j + 1)) (n + 1) :=
    sumRange_congr (fun j => cell (n + 1) n j) (fun j => (n + 1) * (j + 1)) (n + 1)
      (fun j hj => cell_eq (n + 1) n j (by omega))
  rw [h1, h2]

theorem table_succ (n : Nat) : table (n + 1) = table n + layer (n + 1) (n + 1) := by
  rw [layer_top n]
  show sumRange (fun i => sumRange (fun j => (i + 1) * (j + 1)) (n + 1)) n
        + sumRange (fun j => (n + 1) * (j + 1)) (n + 1)
      = sumRange (fun i => sumRange (fun j => (i + 1) * (j + 1)) n) n
        + (sumRange (fun i => (i + 1) * (n + 1)) n + sumRange (fun j => (n + 1) * (j + 1)) (n + 1))
  have h : sumRange (fun i => sumRange (fun j => (i + 1) * (j + 1)) (n + 1)) n
      = sumRange (fun i => sumRange (fun j => (i + 1) * (j + 1)) n) n
        + sumRange (fun i => (i + 1) * (n + 1)) n :=
    sumRange_add (fun i => sumRange (fun j => (i + 1) * (j + 1)) n) (fun i => (i + 1) * (n + 1)) n
  omega

theorem partition (n : Nat) : sumRange (fun k => layer n (k + 1)) n = table n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : sumRange (fun k => layer (n + 1) (k + 1)) n = sumRange (fun k => layer n (k + 1)) n :=
      sumRange_congr (fun k => layer (n + 1) (k + 1)) (fun k => layer n (k + 1)) n
        (fun k hk => layer_succ n (k + 1) (by omega))
    show sumRange (fun k => layer (n + 1) (k + 1)) n + layer (n + 1) (n + 1) = table (n + 1)
    rw [h, ih, table_succ n]

/-- The table, cut into L's: its total, each L as a cube, each L as row plus column minus the
    corner, each L the same in every bigger table, and the L's adding up to the table. -/
theorem table_cut :
    (∀ n : Nat, Semagram.Table.table n = Semagram.Sums.sumTo n * Semagram.Sums.sumTo n) ∧
    (∀ k : Nat, Semagram.Table.layer k k = k * k * k) ∧
    (∀ k : Nat, Semagram.Table.layer k k + k * k = Semagram.Table.rowCol k) ∧
    (∀ n k : Nat, k ≤ n → Semagram.Table.layer n k = Semagram.Table.layer k k) ∧
    (∀ n : Nat, Semagram.Telescope.sumRange (fun k => Semagram.Table.layer n (k + 1)) n
        = Semagram.Table.table n) :=
  ⟨table_total, layer_cube, layer_add_corner, fun n k h => layer_stable k n h, partition⟩

example : table 3 = 36 := by decide
example : layer 3 3 = 27 := by decide
example : layer 4 2 = 8 := by decide
example : layer 4 4 + 4 * 4 = rowCol 4 := by decide
example : sumRange (fun k => layer 4 (k + 1)) 4 = table 4 := by decide

end Semagram.Table
