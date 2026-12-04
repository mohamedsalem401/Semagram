/-
Rules 43 and 59 grow a checkerboard square: OEIS A269815 counts the ON cells of Rule 35 at stage
2^n - 1, and Lars Blomberg conjectured 14*4^(n-1) - 5*2^n + 1 for n > 0. The entry says Rules 43
and 59 give the same sequence. This proves the formula for Rules 43 and 59 only. At stage 2k the
ON cells are the cells with x + y even in the square |x|, |y| ≤ k (`evenSq k`); at stage 2k + 1
the OFF cells are the cells with x + y odd in the square |x|, |y| ≤ k + 1 (`offB (k + 1)`).
The two rules differ only in bit 4, which these pictures never read. Rule 35, the entry's own
rule, is not proved here: it lacks bit 3, which the square's edge uses, so its picture differs.
Semagram: a269815. Level: fact.

Found by the cycle driver in cycle C010 (role prover, strategy invariant, first repair round; see
cycles/C010.md). The cycle's pinned statement named Rules 35, 43 and 59, so its gate refused this
file; a gate run by hand accepted it for the statement restricted to Rules 43 and 59. Shelved as
Lean accepted it, with docstrings added and unused simp arguments dropped.

Not new: A. R. Cohen's preprint (Zenodo, 20 Nov 2026) proved all three rules first
(`a269815_formula`, `a269815_r43_count_eq_35`, `a269815_r59_count_eq_35`), by a certified digit
automaton. This is an independent proof for Rules 43 and 59.
-/
import Semagram.CA

namespace Semagram.CA

example : windowCount (stage 35 0) 0 = 1 := by decide
example : windowCount (stage 35 1) 1 = 5 := by decide
example : windowCount (stage 35 3) 3 = 37 := by decide
example : windowCount (stage 43 1) 1 = 5 := by decide
example : windowCount (stage 43 3) 3 = 37 := by decide
example : windowCount (stage 59 1) 1 = 5 := by decide
example : windowCount (stage 59 3) 3 = 37 := by decide

end Semagram.CA

namespace Semagram.CA

open Semagram.Telescope

/-- The cells with x + y odd in the square |x|, |y| ≤ k. -/
def offB (k : Nat) (x y : Int) : Bool :=
  decide ((x + y) % 2 = 1 ∧ -(k : Int) ≤ x ∧ x ≤ (k : Int) ∧ -(k : Int) ≤ y ∧ y ≤ (k : Int))

/-- The picture at stage 2k: ON exactly on the cells with x + y even in |x|, |y| ≤ k. -/
def evenSq (k : Nat) : Int → Int → Bool := fun x y =>
  decide ((x + y) % 2 = 0 ∧ -(k : Int) ≤ x ∧ x ≤ (k : Int) ∧ -(k : Int) ≤ y ∧ y ≤ (k : Int))

/-- The picture at stage 2k - 1: ON except the cells `offB k`. -/
def oddSq (k : Nat) : Int → Int → Bool := fun x y => !offB k x y

/-- The cells `offB m` in row i of the window of half-side s. -/
def offRow (m s i : Nat) : Nat :=
  sumRange (fun j => bitOf (offB m ((i : Int) - (s : Int)) ((j : Int) - (s : Int)))) (2 * s + 1)

theorem r43_cases7 (x : Int) (k : Nat) :
    x ≤ -(k : Int) - 2 ∨ x = -(k : Int) - 1 ∨ x = -(k : Int) ∨
      (-(k : Int) + 1 ≤ x ∧ x ≤ (k : Int) - 1) ∨ x = (k : Int) ∨ x = (k : Int) + 1 ∨
      (k : Int) + 2 ≤ x := by
  omega

theorem r43_parity (x y : Int) : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega

set_option maxHeartbeats 0 in
/-- From stage 2k to stage 2k + 1. -/
theorem r43_step_even (r : Nat) (h0 : r.testBit 0 = true) (h1 : r.testBit 1 = true)
    (h2 : r.testBit 2 = false) (h6 : r.testBit 6 = false) (h8 : r.testBit 8 = false)
    (k : Nat) : step r (evenSq k) = oddSq (k + 1) := by
  funext x y
  simp only [step, neighbours, evenSq, oddSq, offB]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    rcases ca_cases5 x with hx | hx | hx | hx | hx <;>
    rcases ca_cases5 y with hy | hy | hy | hy | hy <;>
    rcases r43_parity x y with hp | hp <;>
    simp (disch := omega) only [decide_eq_true, decide_eq_false, bitOf_tt, bitOf_ff,
      Bool.not_true, Bool.not_false, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one,
      Nat.reduceAdd, Nat.reduceMul, h0, h1, h2] <;> omega
  · rcases r43_cases7 x k with hx | hx | hx | hx | hx | hx | hx <;>
    rcases r43_cases7 y k with hy | hy | hy | hy | hy | hy | hy <;>
    rcases r43_parity x y with hp | hp <;>
    simp (disch := omega) only [decide_eq_true, decide_eq_false, bitOf_tt, bitOf_ff,
      Bool.not_true, Bool.not_false, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one,
      Nat.reduceAdd, Nat.reduceMul, h0, h1, h2, h6, h8] <;> omega

set_option maxHeartbeats 0 in
/-- From stage 2k + 1 to stage 2k + 2. -/
theorem r43_step_odd (r : Nat) (h1 : r.testBit 1 = true) (h3 : r.testBit 3 = true)
    (h5 : r.testBit 5 = true) (h7 : r.testBit 7 = false) (h8 : r.testBit 8 = false)
    (h9 : r.testBit 9 = false) (k : Nat) : step r (oddSq (k + 1)) = evenSq (k + 1) := by
  funext x y
  simp only [step, neighbours, evenSq, oddSq, offB]
  rcases r43_cases7 x (k + 1) with hx | hx | hx | hx | hx | hx | hx <;>
  rcases r43_cases7 y (k + 1) with hy | hy | hy | hy | hy | hy | hy <;>
  rcases r43_parity x y with hp | hp <;>
  simp (disch := omega) only [decide_eq_true, decide_eq_false, bitOf_tt, bitOf_ff,
    Bool.not_true, Bool.not_false, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one,
    Nat.reduceAdd, Nat.reduceMul, h1, h3, h5, h7, h8, h9] <;> omega

set_option maxHeartbeats 0 in
theorem r43_origin : origin = evenSq 0 := by
  funext x y
  simp only [origin, evenSq]
  rcases ca_cases5 x with hx | hx | hx | hx | hx <;>
  rcases ca_cases5 y with hy | hy | hy | hy | hy <;>
  simp (disch := omega) only [ca_beq_true, ca_beq_false, decide_eq_true, decide_eq_false,
    Bool.and_true, Bool.and_false] <;> omega

/-- By induction: stage 2k is `evenSq k` and stage 2k + 1 is `oddSq (k + 1)`. -/
theorem r43_stage (r : Nat) (hE : ∀ k, step r (evenSq k) = oddSq (k + 1))
    (hO : ∀ k, step r (oddSq (k + 1)) = evenSq (k + 1)) :
    ∀ k, stage r (2 * k) = evenSq k ∧ stage r (2 * k + 1) = oddSq (k + 1) := by
  intro k
  induction k with
  | zero =>
    have h0 : stage r 0 = evenSq 0 := r43_origin
    refine ⟨h0, ?_⟩
    show step r (stage r 0) = oddSq (0 + 1)
    rw [h0]
    exact hE 0
  | succ k ih =>
    have h1 : stage r (2 * (k + 1)) = evenSq (k + 1) := by
      have e : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [e]
      show step r (stage r (2 * k + 1)) = evenSq (k + 1)
      rw [ih.2]
      exact hO k
    refine ⟨h1, ?_⟩
    show step r (stage r (2 * (k + 1))) = oddSq (k + 1 + 1)
    rw [h1]
    exact hE (k + 1)

theorem r43_ext (f g : Nat → Nat) (h : ∀ i, f i = g i) : ∀ n, sumRange f n = sumRange g n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumRange f n + f n = sumRange g n + g n
    rw [ih, h n]

theorem r43_sum2 (F G : Nat → Nat → Nat) (n : Nat) (h : ∀ i j, F i j + G i j = 1) :
    sumRange (fun i => sumRange (F i) n) n + sumRange (fun i => sumRange (G i) n) n
      = n * n := by
  have row : ∀ i, sumRange (F i) n + sumRange (G i) n = n := by
    intro i
    have ha : sumRange (fun j => F i j + G i j) n = sumRange (F i) n + sumRange (G i) n :=
      sumRange_add (F i) (G i) n
    have hb := r43_ext (fun j => F i j + G i j) (fun _ => 1) (h i) n
    have hc := sumRange_one n
    omega
  have ha : sumRange (fun i => sumRange (F i) n + sumRange (G i) n) n =
      sumRange (fun i => sumRange (F i) n) n + sumRange (fun i => sumRange (G i) n) n :=
    sumRange_add _ _ n
  have hb := r43_ext (fun i => sumRange (F i) n + sumRange (G i) n) (fun _ => n) row n
  have hc := winSumConst (fun _ => n) n n (fun _ _ => rfl)
  omega

theorem r43_compl (b : Bool) : bitOf (!b) + bitOf b = 1 := by
  cases b <;> rfl

theorem r43_row_pre (m s : Nat) (x : Int) :
    ∀ L, L ≤ s - m → sumRange (fun j => bitOf (offB m x ((j : Int) - (s : Int)))) L = 0 := by
  intro L
  induction L with
  | zero => intro _; rfl
  | succ L ih =>
    intro hL
    have h : offB m x ((L : Int) - (s : Int)) = false := by
      unfold offB
      exact decide_eq_false (by omega)
    have h2 := ih (by omega)
    show sumRange (fun j => bitOf (offB m x ((j : Int) - (s : Int)))) L +
      bitOf (offB m x ((L : Int) - (s : Int))) = 0
    rw [h]
    have hb : bitOf false = 0 := bitOf_ff
    omega

theorem r43_row_mid (m s : Nat) (x : Int) (p : Nat) (hp : p ≤ 1)
    (hpx : (x - (m : Int) - (p : Int)) % 2 = 0) (hx1 : -(m : Int) ≤ x) (hx2 : x ≤ (m : Int))
    (hms : m ≤ s) :
    ∀ t, t ≤ 2 * m + 1 →
      sumRange (fun j => bitOf (offB m x ((j : Int) - (s : Int)))) (s - m + t) = (t + p) / 2 := by
  intro t
  induction t with
  | zero =>
    intro _
    have h := r43_row_pre m s x (s - m) (Nat.le_refl _)
    show sumRange (fun j => bitOf (offB m x ((j : Int) - (s : Int)))) (s - m) = (0 + p) / 2
    omega
  | succ t ih =>
    intro ht
    have e : s - m + (t + 1) = s - m + t + 1 := by omega
    rw [e]
    have h2 := ih (by omega)
    show sumRange (fun j => bitOf (offB m x ((j : Int) - (s : Int)))) (s - m + t) +
      bitOf (offB m x (((s - m + t : Nat) : Int) - (s : Int))) = (t + 1 + p) / 2
    cases hd : offB m x (((s - m + t : Nat) : Int) - (s : Int))
    · unfold offB at hd
      have hd' := of_decide_eq_false hd
      have hb : bitOf false = 0 := bitOf_ff
      omega
    · unfold offB at hd
      have hd' := of_decide_eq_true hd
      have hb : bitOf true = 1 := bitOf_tt
      omega

theorem r43_row_tail (m s : Nat) (x : Int) :
    ∀ u, sumRange (fun j => bitOf (offB m x ((j : Int) - (s : Int)))) (s + m + 1 + u) =
      sumRange (fun j => bitOf (offB m x ((j : Int) - (s : Int)))) (s + m + 1) := by
  intro u
  induction u with
  | zero => rfl
  | succ u ih =>
    have h : offB m x (((s + m + 1 + u : Nat) : Int) - (s : Int)) = false := by
      unfold offB
      exact decide_eq_false (by omega)
    show sumRange (fun j => bitOf (offB m x ((j : Int) - (s : Int)))) (s + m + 1 + u) +
      bitOf (offB m x (((s + m + 1 + u : Nat) : Int) - (s : Int))) =
      sumRange (fun j => bitOf (offB m x ((j : Int) - (s : Int)))) (s + m + 1)
    rw [h]
    have hb : bitOf false = 0 := bitOf_ff
    omega

theorem r43_row_in (m s : Nat) (x : Int) (p : Nat) (hp : p ≤ 1)
    (hpx : (x - (m : Int) - (p : Int)) % 2 = 0) (hx1 : -(m : Int) ≤ x) (hx2 : x ≤ (m : Int))
    (hms : m ≤ s) :
    sumRange (fun j => bitOf (offB m x ((j : Int) - (s : Int)))) (2 * s + 1) = m + p := by
  have h1 := r43_row_mid m s x p hp hpx hx1 hx2 hms (2 * m + 1) (Nat.le_refl _)
  have h2 := r43_row_tail m s x (s - m)
  have e1 : s - m + (2 * m + 1) = s + m + 1 := by omega
  have e2 : s + m + 1 + (s - m) = 2 * s + 1 := by omega
  rw [e1] at h1
  rw [e2] at h2
  omega

theorem r43_row_out (m s : Nat) (x : Int) (hx : x < -(m : Int) ∨ (m : Int) < x) :
    sumRange (fun j => bitOf (offB m x ((j : Int) - (s : Int)))) (2 * s + 1) = 0 := by
  have h := winSumConst (fun j => bitOf (offB m x ((j : Int) - (s : Int)))) 0 (2 * s + 1)
    (fun j _ => by
      have h' : offB m x ((j : Int) - (s : Int)) = false := by
        unfold offB
        exact decide_eq_false (by omega)
      show bitOf (offB m x ((j : Int) - (s : Int))) = 0
      rw [h', bitOf_ff])
  rw [h, Nat.zero_mul]

theorem r43_col_pre (m s : Nat) : ∀ L, L ≤ s - m → sumRange (offRow m s) L = 0 := by
  intro L
  induction L with
  | zero => intro _; rfl
  | succ L ih =>
    intro hL
    have h2 := ih (by omega)
    have h3 : offRow m s L = 0 := r43_row_out m s ((L : Int) - (s : Int)) (by omega)
    show sumRange (offRow m s) L + offRow m s L = 0
    omega

theorem r43_col_mid (m s : Nat) (hms : m ≤ s) :
    ∀ t, t ≤ 2 * m + 1 → sumRange (offRow m s) (s - m + t) = m * t + t / 2 := by
  intro t
  induction t with
  | zero =>
    intro _
    have h := r43_col_pre m s (s - m) (Nat.le_refl _)
    show sumRange (offRow m s) (s - m) = m * 0 + 0 / 2
    omega
  | succ t ih =>
    intro ht
    have e : s - m + (t + 1) = s - m + t + 1 := by omega
    rw [e]
    have h2 := ih (by omega)
    have h3 : offRow m s (s - m + t) = m + t % 2 :=
      r43_row_in m s (((s - m + t : Nat) : Int) - (s : Int)) (t % 2) (by omega) (by omega)
        (by omega) (by omega) hms
    show sumRange (offRow m s) (s - m + t) + offRow m s (s - m + t) =
      m * (t + 1) + (t + 1) / 2
    rw [Nat.mul_add, Nat.mul_one]
    omega

theorem r43_col_tail (m s : Nat) :
    ∀ u, sumRange (offRow m s) (s + m + 1 + u) = sumRange (offRow m s) (s + m + 1) := by
  intro u
  induction u with
  | zero => rfl
  | succ u ih =>
    have h3 : offRow m s (s + m + 1 + u) = 0 :=
      r43_row_out m s (((s + m + 1 + u : Nat) : Int) - (s : Int)) (by omega)
    show sumRange (offRow m s) (s + m + 1 + u) + offRow m s (s + m + 1 + u) =
      sumRange (offRow m s) (s + m + 1)
    omega

theorem r43_offCount (m s : Nat) (hms : m ≤ s) :
    sumRange (fun i => sumRange (fun j => bitOf (offB m ((i : Int) - (s : Int))
      ((j : Int) - (s : Int)))) (2 * s + 1)) (2 * s + 1) = 2 * (m * m) + 2 * m := by
  show sumRange (offRow m s) (2 * s + 1) = 2 * (m * m) + 2 * m
  have h1 := r43_col_mid m s hms (2 * m + 1) (Nat.le_refl _)
  have h2 := r43_col_tail m s (s - m)
  have e1 : s - m + (2 * m + 1) = s + m + 1 := by omega
  have e2 : s + m + 1 + (s - m) = 2 * s + 1 := by omega
  rw [e1] at h1
  rw [e2] at h2
  have e3 : m * (2 * m + 1) = 2 * (m * m) + m := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
  omega

/-- The window of half-side s ≥ m misses the 2m^2 + 2m cells of `offB m`. -/
theorem r43_window (m s : Nat) (hms : m ≤ s) :
    windowCount (oddSq m) s + (2 * (m * m) + 2 * m) = (2 * s + 1) * (2 * s + 1) := by
  have hc : sumRange (fun i => sumRange (fun j => bitOf (oddSq m ((i : Int) - (s : Int))
        ((j : Int) - (s : Int)))) (2 * s + 1)) (2 * s + 1) +
      sumRange (fun i => sumRange (fun j => bitOf (offB m ((i : Int) - (s : Int))
        ((j : Int) - (s : Int)))) (2 * s + 1)) (2 * s + 1) = (2 * s + 1) * (2 * s + 1) :=
    r43_sum2 (fun i j => bitOf (oddSq m ((i : Int) - (s : Int)) ((j : Int) - (s : Int))))
      (fun i j => bitOf (offB m ((i : Int) - (s : Int)) ((j : Int) - (s : Int)))) (2 * s + 1)
      (fun i j => r43_compl (offB m ((i : Int) - (s : Int)) ((j : Int) - (s : Int))))
  have hoff := r43_offCount m s hms
  have hw : windowCount (oddSq m) s = sumRange (fun i => sumRange (fun j =>
      bitOf (oddSq m ((i : Int) - (s : Int)) ((j : Int) - (s : Int)))) (2 * s + 1))
      (2 * s + 1) := rfl
  omega

theorem r43_arith (W s k : Nat) (hs : s = 2 * k + 1)
    (hW : W + (2 * ((k + 1) * (k + 1)) + 2 * (k + 1)) = (2 * s + 1) * (2 * s + 1)) :
    2 * W + 10 * ((k + 1) * 2) = 7 * ((k + 1) * 2 * ((k + 1) * 2)) + 2 := by
  subst hs
  simp only [Nat.two_mul, Nat.mul_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    at hW ⊢
  omega

theorem r43_arith2 (W s q : Nat) (hs : s + 1 = q * 2) (hq : 0 < q)
    (hW : W + (2 * (q * q) + 2 * q) = (2 * s + 1) * (2 * s + 1)) :
    2 * W + 10 * (q * 2) = 7 * (q * 2 * (q * 2)) + 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  exact r43_arith W s k (by omega) hW

/-- The bits of Rules 43 and 59 that the proof reads. Bit 4, where they differ, is not one. -/
theorem r43_bits : ∀ r ∈ ([43, 59] : List Nat),
    r.testBit 0 = true ∧ r.testBit 1 = true ∧ r.testBit 2 = false ∧ r.testBit 3 = true ∧
    r.testBit 5 = true ∧ r.testBit 6 = false ∧ r.testBit 7 = false ∧ r.testBit 8 = false ∧
    r.testBit 9 = false := by
  decide

/-- OEIS A269815 for Rules 43 and 59: 14*4^(n-1) - 5*2^n + 1 ON cells at stage 2^n - 1,
    for n ≥ 1, multiplied by 2 to avoid subtraction. -/
theorem rule43_59_conjecture : ∀ r, r ∈ ([43, 59] : List Nat) → ∀ n s, 1 ≤ n →
    s + 1 = 2 ^ n → 2 * windowCount (stage r s) s + 10 * 2 ^ n = 7 * 4 ^ n + 2 := by
  intro r hr n s hn hs
  obtain ⟨h0, h1, h2, h3, h5, h6, h7, h8, h9⟩ := r43_bits r hr
  have hE := r43_step_even r h0 h1 h2 h6 h8
  have hO := r43_step_odd r h1 h3 h5 h7 h8 h9
  cases n with
  | zero => exact absurd hn (by decide)
  | succ j =>
    have hp : 0 < 2 ^ j := pow2_pos j
    have e : 2 ^ (j + 1) = 2 ^ j * 2 := by rw [Nat.pow_succ]
    have h4 : 4 ^ (j + 1) = 2 ^ (j + 1) * 2 ^ (j + 1) := four_pow (j + 1)
    have hs' : s = 2 * (2 ^ j - 1) + 1 := by omega
    have hK : 2 ^ j - 1 + 1 = 2 ^ j := by omega
    have hst : stage r s = oddSq (2 ^ j) := by
      have h := (r43_stage r hE hO (2 ^ j - 1)).2
      rw [hK] at h
      rw [hs']
      exact h
    have hW := r43_window (2 ^ j) s (by omega)
    rw [hst, h4, e]
    exact r43_arith2 _ s (2 ^ j) (by omega) hp hW

end Semagram.CA
