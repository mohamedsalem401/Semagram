/-
Proof methods, each stated once as a theorem: the shape of an argument, proved in Lean.
Semagrams: induction, strong-induction, contradiction, contraposition, counterexample,
case-analysis, infinite-descent, invariant, double-counting, pigeonhole. Level: method.
-/
import Semagram.Telescope

namespace Semagram.Methods

open Semagram.Telescope

/-- Induction: true at 0, and passed on from each number to the next, so true for every number. -/
theorem induction (P : Nat → Prop) (zero : P 0) (step : ∀ n, P n → P (n + 1)) : ∀ n, P n
  | 0 => zero
  | n + 1 => step n (induction P zero step n)

/-- Strong induction: if a number is true as soon as every smaller number is, all numbers are. -/
theorem strong_induction (P : Nat → Prop) (step : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  have below : ∀ k m, m < k → P m := by
    intro k
    induction k with
    | zero => intro m hm; exact absurd hm (Nat.not_lt_zero m)
    | succ k ih =>
      intro m hm
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with h | h
      · exact ih m h
      · subst h; exact step m ih
  intro n
  exact below (n + 1) n (Nat.lt_succ_self n)

/-- Contradiction: if supposing `p` false leads to an absurdity, `p` is true. -/
theorem by_contradiction (p : Prop) (absurdity : ¬p → False) : p :=
  Classical.byContradiction absurdity

/-- Contraposition: to show `p` gives `q`, show that without `q` there is no `p`. -/
theorem contraposition (p q : Prop) (back : ¬q → ¬p) : p → q :=
  fun hp => Classical.byContradiction fun hq => back hq hp

/-- Counterexample: one case where `P` fails is enough to refute "`P` holds for all". -/
theorem counterexample {α : Type} (P : α → Prop) (x : α) (fails : ¬P x) : ¬∀ y, P y :=
  fun all => fails (all x)

/-- Case analysis: if `r` follows when `p` holds and also when it does not, `r` holds. -/
theorem by_cases (p r : Prop) (yes : p → r) (no : ¬p → r) : r :=
  (Classical.em p).elim yes no

/-- Infinite descent: if every number with property `P` has a smaller one with `P`, none has it. -/
theorem infinite_descent (P : Nat → Prop) (down : ∀ n, P n → ∃ m, m < n ∧ P m) : ∀ n, ¬P n :=
  strong_induction (fun n => ¬P n) fun n smaller hn =>
    match down n hn with
    | ⟨m, hm, hpm⟩ => smaller m hm hpm

/-- `iterate f n s` makes the move `f` from `s`, `n` times. -/
def iterate {α : Type} (f : α → α) : Nat → α → α
  | 0, s => s
  | n + 1, s => iterate f n (f s)

/-- Invariant: a property that every move keeps still holds after any number of moves. -/
theorem invariant {α : Type} (I : α → Prop) (f : α → α) (keeps : ∀ s, I s → I (f s)) :
    ∀ n s, I s → I (iterate f n s)
  | 0, _, h => h
  | n + 1, s, h => invariant I f keeps n (f s) (keeps s h)

/-- Adding nothing, any number of times, gives nothing. -/
theorem sumRange_zero_fn (n : Nat) : sumRange (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRange, ih]

/-- Double counting: adding up a table row by row or column by column gives the same total. -/
theorem double_counting (f : Nat → Nat → Nat) (m n : Nat) :
    sumRange (fun i => sumRange (fun j => f i j) n) m =
      sumRange (fun j => sumRange (fun i => f i j) m) n := by
  induction m with
  | zero => simp only [sumRange]; exact (sumRange_zero_fn n).symm
  | succ k ih =>
    simp only [sumRange]
    rw [sumRange_add, ih]

/-- Close one hole: holes above `c` move down by one, so a pigeon not in hole `c` keeps its place
in the order and the number of holes drops by one. -/
def closeHole (c k : Nat) : Nat := if k < c then k else k - 1

/-- Pigeonhole: `n + 1` pigeons in `n` holes, so two share a hole. Pigeon `i`, for `i ≤ n`, sits
in hole `f i < n`. -/
theorem pigeonhole (n : Nat) :
    ∀ f : Nat → Nat, (∀ i, i ≤ n → f i < n) → ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by
  induction n with
  | zero => intro f h; exact absurd (h 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | succ n ih =>
    intro f h
    by_cases hit : ∃ i, i ≤ n ∧ f i = f (n + 1)
    · obtain ⟨i, hi, he⟩ := hit
      exact ⟨i, n + 1, Nat.lt_succ_of_le hi, Nat.le_refl _, he⟩
    · -- The last pigeon's hole is its own: close it, and the first `n + 1` pigeons fit in `n` holes.
      have apart : ∀ i, i ≤ n → f i ≠ f (n + 1) := fun i hi he => hit ⟨i, hi, he⟩
      have last := h (n + 1) (Nat.le_refl _)
      have fits : ∀ i, i ≤ n → closeHole (f (n + 1)) (f i) < n := by
        intro i hi
        have hf := h i (Nat.le_succ_of_le hi)
        have ha := apart i hi
        unfold closeHole
        split <;> omega
      obtain ⟨i, j, hij, hjn, he⟩ := ih (fun k => closeHole (f (n + 1)) (f k)) fits
      refine ⟨i, j, hij, Nat.le_succ_of_le hjn, ?_⟩
      have hi := apart i (by omega)
      have hj := apart j hjn
      simp only [closeHole] at he
      split at he <;> split at he <;> omega

end Semagram.Methods
