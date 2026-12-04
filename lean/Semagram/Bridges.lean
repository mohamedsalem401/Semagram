/-
Bridges between fields. A bridge is a `structure`, never an axiom: it says what one field's
picture is, and a theorem about it carries the picture into another field's facts. Each bridge
here proves at least two facts that are usually proved inside their own field.
Semagrams: gnomons, pascal-columns, orbits. Level: theory.
-/
import Semagram.Powers
import Semagram.Methods

namespace Semagram.Bridges

open Semagram.Sums Semagram.Telescope Semagram.Powers Semagram.Methods

/-! ### Geometry to arithmetic: a square grown by L-shaped bands -/

/-- A square grown band by band. After `k` bands its side is `side k`; band `k` is an L-shape,
a gnomon, of `piece k` unit cells. -/
structure Gnomons (side piece : Nat → Nat) : Prop where
  start : side 0 = 0
  grow : ∀ k, side (k + 1) * side (k + 1) = side k * side k + piece k

/-- Counting the cells band by band counts the whole square. -/
theorem Gnomons.sum {side piece : Nat → Nat} (g : Gnomons side piece) (n : Nat) :
    sumRange piece n = side n * side n := by
  induction n with
  | zero => simp [sumRange, g.start]
  | succ k ih => rw [sumRange, ih, g.grow]

/-- A band of width `w` around a square of side `s` has `w (2s + w)` cells: two arms of
`w s` and a `w` by `w` corner. -/
theorem band (s w : Nat) : (s + w) * (s + w) = s * s + w * (2 * s + w) := by grind

/-- Bands of width one around the squares of side 0, 1, 2, ...: their cells are the odd numbers. -/
theorem odd_gnomons : Gnomons (fun k => k) (fun k => 2 * k + 1) :=
  ⟨rfl, fun k => by rw [band k 1]; grind⟩

/-- Bands of width `k + 1` around the squares of side `1 + ... + k`: their cells are the cubes,
because the band is `(k + 1) (2 (1 + ... + k) + k + 1) = (k + 1) (k (k + 1) + k + 1)`. -/
theorem cube_gnomons : Gnomons sumTo (fun k => (k + 1) * (k + 1) * (k + 1)) := by
  refine ⟨rfl, fun k => ?_⟩
  show (sumTo k + (k + 1)) * (sumTo k + (k + 1)) = sumTo k * sumTo k + (k + 1) * (k + 1) * (k + 1)
  rw [band, two_mul_sumTo]
  grind

/-- The odd numbers fill a square, read off the picture. -/
theorem sum_odd_by_gnomons (n : Nat) : sumRange (fun k => 2 * k + 1) n = n * n :=
  odd_gnomons.sum n

/-- Nicomachus, read off the picture: the cubes are the bands around the triangular squares. -/
theorem nicomachus_by_gnomons (n : Nat) :
    sumRange (fun k => (k + 1) * (k + 1) * (k + 1)) n = sumTo n * sumTo n :=
  cube_gnomons.sum n

/-! ### Counting to arithmetic: columns of Pascal's triangle -/

/-- `f` is column `k` of Pascal's triangle read from its top: `f n = choose (n + k) k`. -/
structure Column (k : Nat) (f : Nat → Nat) : Prop where
  eq : ∀ n, f n = choose (n + k) k

theorem choose_self : ∀ k, choose k k = 1
  | 0 => rfl
  | k + 1 => by rw [pascal, choose_self k, choose_eq_zero_of_lt k (k + 1) (Nat.lt_succ_self k)]

/-- Two names for one column are the same column. -/
theorem Column.congr {k : Nat} {f g : Nat → Nat} (c : Column k f) (h : ∀ n, g n = f n) :
    Column k g :=
  ⟨fun n => by rw [h, c.eq]⟩

/-- Adding down a column gives the next column: the hockey stick, read as a sequence. -/
theorem Column.next {k : Nat} {f : Nat → Nat} (c : Column k f) :
    Column (k + 1) (fun n => sumRange f (n + 1)) := by
  refine ⟨fun n => ?_⟩
  induction n with
  | zero =>
    show 0 + f 0 = choose (0 + (k + 1)) (k + 1)
    rw [c.eq]
    simp only [Nat.zero_add, choose_self]
  | succ m ih =>
    show sumRange f (m + 1) + f (m + 1) = choose (m + 1 + (k + 1)) (k + 1)
    rw [ih, c.eq, show m + 1 + (k + 1) = (m + 1 + k) + 1 by omega, pascal,
      show m + (k + 1) = m + 1 + k by omega]
    omega

/-- The top column: all ones. -/
theorem ones_column : Column 0 (fun _ => 1) := ⟨fun n => (choose_zero_right (n + 0)).symm⟩

/-- Column 1 is the counting numbers. -/
theorem counting_column : Column 1 (fun n => n + 1) :=
  ones_column.next.congr fun n => (sumRange_one (n + 1)).symm

/-- Column 2 is the triangular numbers `1 + 2 + ... + (n + 1)`. -/
theorem triangular_column : Column 2 (fun n => sumTo (n + 1)) :=
  counting_column.next.congr fun n => (sumRange_succ_eq_sumTo (n + 1)).symm

/-- Column 3 is the sums of triangular numbers, the tetrahedral numbers. -/
theorem tetrahedral_column : Column 3 (fun n => sumRange (fun i => sumTo (i + 1)) (n + 1)) :=
  triangular_column.next

/-- Gauss, read off Pascal's triangle: the triangular numbers are column 2, and two copies of
`choose (n + 2) 2` are an `(n + 1)` by `(n + 2)` rectangle. -/
theorem gauss_by_pascal (n : Nat) : 2 * sumTo (n + 1) = (n + 1) * (n + 2) := by
  rw [triangular_column.eq n]
  exact two_mul_choose_two (n + 1)

/-- Six copies of column 3 are a box: `6 choose (n + 3) 3 = (n + 1)(n + 2)(n + 3)`. -/
theorem six_mul_choose_three (n : Nat) : 6 * choose (n + 3) 3 = (n + 1) * (n + 2) * (n + 3) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have h2 := two_mul_choose_two (m + 2)
    rw [show m + 1 + 3 = (m + 3) + 1 by omega, pascal, Nat.mul_add, ih]
    show 6 * choose (m + 2 + 1) 2 + (m + 1) * (m + 2) * (m + 3) = (m + 1 + 1) * (m + 1 + 2) * (m + 1 + 3)
    grind

/-- The sum of the first `n + 1` triangular numbers, read off Pascal's triangle:
`6 (1 + 3 + 6 + ... + T(n + 1)) = (n + 1)(n + 2)(n + 3)`. -/
theorem tetrahedral_by_pascal (n : Nat) :
    6 * sumRange (fun i => sumTo (i + 1)) (n + 1) = (n + 1) * (n + 2) * (n + 3) := by
  rw [tetrahedral_column.eq n]
  exact six_mul_choose_three n

/-! ### Dynamics to number theory: an orbit that reaches every number -/

/-- A system on `α` whose orbit from `start`, under the move `f`, reaches every state. Then an
invariant of the system, a property each move keeps, holds for every state. -/
structure Reaches {α : Type} (f : α → α) (start : α) : Prop where
  all : ∀ x, ∃ k, iterate f k start = x

/-- An invariant that holds at the start holds everywhere the orbit reaches: everywhere. -/
theorem Reaches.everywhere {α : Type} {f : α → α} {start : α} (r : Reaches f start) (I : α → Prop)
    (base : I start) (keeps : ∀ s, I s → I (f s)) : ∀ x, I x := fun x =>
  match r.all x with
  | ⟨k, hk⟩ => hk ▸ invariant I f keeps k start base

theorem iterate_succ_from (k s : Nat) : iterate Nat.succ k s = s + k := by
  induction k generalizing s with
  | zero => rfl
  | succ j ih => show iterate Nat.succ j (s + 1) = s + (j + 1); rw [ih]; omega

/-- Counting up from zero reaches every number. -/
theorem succ_reaches : Reaches Nat.succ 0 := ⟨fun x => ⟨x, by rw [iterate_succ_from]; omega⟩⟩

/-- `n^3 - n` is a multiple of 3: the remainder is an invariant of counting up, since each step
adds `3 n (n + 1)`. -/
theorem cube_by_orbit : ∀ n : Nat, ∃ q, n ^ 3 = n + 3 * q :=
  succ_reaches.everywhere _ ⟨0, rfl⟩ fun s ⟨q, hq⟩ =>
    ⟨q + s * s + s, by show (s + 1) ^ 3 = s + 1 + 3 * (q + s * s + s); grind⟩

/-- Fermat's little theorem for 5: `n^5 - n` is a multiple of 5, because each step adds
`5 (n^4 + 2 n^3 + 2 n^2 + n)`, a multiple of 5. -/
theorem fermat_five_by_orbit : ∀ n : Nat, ∃ q, n ^ 5 = n + 5 * q :=
  succ_reaches.everywhere _ ⟨0, rfl⟩ fun s ⟨q, hq⟩ =>
    ⟨q + s ^ 4 + 2 * s ^ 3 + 2 * s ^ 2 + s, by
      show (s + 1) ^ 5 = s + 1 + 5 * (q + s ^ 4 + 2 * s ^ 3 + 2 * s ^ 2 + s); grind⟩

end Semagram.Bridges
