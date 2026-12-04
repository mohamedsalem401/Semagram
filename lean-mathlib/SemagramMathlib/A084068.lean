module

public import Mathlib.NumberTheory.PellMatiyasevic
public import Mathlib.Order.WellFounded
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# OEIS A084068: the gcd of the square-triangular pairs

A084068 is defined by `a(1) = 1`, `a(2) = 2`, `a(2k) = 2 a(2k - 1) - a(2k - 2)` and
`a(2k + 1) = 4 a(2k) - a(2k - 1)`. Since July 2025 the entry has conjectured that
`a(n) = gcd(A001108(n), A001109(n))`: A001108 lists the `N` whose triangular number
`N (N + 1) / 2` is a square, and A001109 the roots `m` of those squares. This file proves it.

The square-triangular pairs `N (N + 1) = 2 m^2` are the solutions of Pell's equation
`(2N + 1)^2 - 8 m^2 = 1`, so Mathlib's `Pell.eq_pell` lists them all. In the Pell numbers `P`
and their companions `H`, with `H^2 - 2 P^2 = (-1)^n`, the `n`-th pair is `m = P H` with
`N = 2 P^2, N + 1 = H^2` for even `n` and `N = H^2, N + 1 = 2 P^2` for odd `n`. Since `H` and
`2 P` share no factor, the gcd is `P` for even `n` and `H` for odd `n`, which is what the
recurrence makes `a(n)`.

OEIS data is CC BY-SA 4.0. Semagram: a084068.
-/

@[expose] public section

namespace SemagramMathlib.A084068

/-- `N` is in OEIS A001108: the `N`-th triangular number, `N (N + 1) / 2`, is a square. -/
def TriangularIsSquare (N : ℕ) : Prop := ∃ m, N * (N + 1) / 2 = m ^ 2

/-- `m` is in OEIS A001109: `m ^ 2` is a triangular number. -/
def SquareIsTriangular (m : ℕ) : Prop := ∃ N, N * (N + 1) / 2 = m ^ 2

/-- OEIS A084068 as its entry defines it. -/
def IsA084068 (a : ℕ → ℤ) : Prop :=
  a 1 = 1 ∧ a 2 = 2 ∧ (∀ k, 2 ≤ k → a (2 * k) = 2 * a (2 * k - 1) - a (2 * k - 2)) ∧
    ∀ k, 1 ≤ k → a (2 * k + 1) = 4 * a (2 * k) - a (2 * k - 1)

/-- A084068 by its recurrence. `a 0 = 0` is not in the entry; it makes `a 2 = 2 a 1 - a 0`. -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => if n % 2 = 0 then 2 * a (n + 1) - a n else 4 * a (n + 1) - a n

/-- The Pell numbers, OEIS A000129. -/
def P : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * P (n + 1) + P n

/-- Their companions, OEIS A001333: `1, 1, 3, 7, 17, 41, …`. -/
def H (n : ℕ) : ℤ := P (n + 1) - P n

theorem P_succ_succ (n : ℕ) : P (n + 2) = 2 * P (n + 1) + P n := rfl

theorem H_succ (n : ℕ) : H (n + 1) = P (n + 1) + P n := by
  unfold H; rw [P_succ_succ]; ring

theorem H_succ_succ (n : ℕ) : H (n + 2) = 3 * P (n + 1) + P n := by
  rw [H_succ, P_succ_succ]; ring

/-- Cassini's identity for the Pell numbers: `H n ^ 2 - 2 P n ^ 2 = (-1) ^ n`. -/
theorem cassini (n : ℕ) : H n ^ 2 - 2 * P n ^ 2 = (-1) ^ n := by
  induction n with
  | zero => simp [H, P]
  | succ n ih =>
    rw [H_succ, pow_succ (-1 : ℤ) n]
    unfold H at ih
    linear_combination (-1 : ℤ) * ih

theorem P_nonneg_mono (n : ℕ) : 0 ≤ P n ∧ P n ≤ P (n + 1) := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    refine ⟨ih.1.trans ih.2, ?_⟩
    rw [P_succ_succ]
    linarith [ih.1, ih.2]

theorem P_nonneg (n : ℕ) : 0 ≤ P n := (P_nonneg_mono n).1

theorem H_nonneg (n : ℕ) : 0 ≤ H n := by
  unfold H; linarith [(P_nonneg_mono n).2]

/-- The recurrence picks out `P` at even places and `H` at odd ones. -/
theorem a_eq (n : ℕ) : a n = if n % 2 = 0 then P n else H n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | n + 2, ih =>
      have h0 := ih n (by omega)
      have h1 := ih (n + 1) (by omega)
      rw [a, h0, h1, H_succ_succ, H_succ]
      unfold H
      rw [P_succ_succ]
      split_ifs <;> omega

/-- Any sequence meeting the entry's definition is `a` from `n = 1` on. -/
theorem eq_a {b : ℕ → ℤ} (hb : IsA084068 b) : ∀ n, 1 ≤ n → b n = a n := by
  obtain ⟨h1, h2, heven, hodd⟩ := hb
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    match n, ih, hn with
    | 1, _, _ => rw [h1]; rfl
    | 2, _, _ => rw [h2]; rfl
    | n + 3, ih, _ =>
      have i1 := ih (n + 1) (by omega) (by omega)
      have i2 := ih (n + 2) (by omega) (by omega)
      show b (n + 3) = if (n + 1) % 2 = 0 then 2 * a (n + 2) - a (n + 1) else 4 * a (n + 2) - a (n + 1)
      rcases Nat.mod_two_eq_zero_or_one n with e | e
      · -- `n + 3` is odd: `n + 3 = 2k + 1` with `k = n / 2 + 1`.
        have k := hodd (n / 2 + 1) (by omega)
        have ek : 2 * (n / 2 + 1) + 1 = n + 3 := by omega
        have ek' : 2 * (n / 2 + 1) = n + 2 := by omega
        have ek'' : 2 * (n / 2 + 1) - 1 = n + 1 := by omega
        rw [ek'', ek, ek', i1, i2] at k
        rw [k]
        split <;> omega
      · -- `n + 3` is even: `n + 3 = 2k` with `k = n / 2 + 2`.
        have k := heven (n / 2 + 2) (by omega)
        have ek : 2 * (n / 2 + 2) = n + 3 := by omega
        have ek' : 2 * (n / 2 + 2) - 1 = n + 2 := by omega
        have ek'' : 2 * (n / 2 + 2) - 2 = n + 1 := by omega
        rw [ek', ek'', ek, i1, i2] at k
        rw [k]
        split <;> omega

theorem a_isA084068 : IsA084068 a := by
  refine ⟨rfl, rfl, fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have e : 2 * (j + 2) = 2 * j + 2 + 2 := by ring
    rw [e, a]
    split
    · congr 2
    · omega
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have e : 2 * (j + 1) + 1 = 2 * j + 1 + 2 := by ring
    rw [e, a]
    split
    · omega
    · congr 2

/-! ## The square-triangular pairs, through Pell's equation `x^2 - 8 y^2 = 1` -/

theorem one_lt_three : 1 < 3 := by decide

/-- Mathlib's Pell solutions for `a = 3`, `d = 3 * 3 - 1 = 8`. -/
abbrev x (n : ℕ) : ℕ := Pell.xn one_lt_three n

abbrev y (n : ℕ) : ℕ := Pell.yn one_lt_three n

/-- The `n`-th Pell solution in the Pell numbers: `x = H^2 + 2 P^2` and `y = P H`. -/
theorem xy_eq : ∀ n, ((x n : ℤ) = H n ^ 2 + 2 * P n ^ 2 ∧ (y n : ℤ) = P n * H n) ∧
    ((x (n + 1) : ℤ) = H (n + 1) ^ 2 + 2 * P (n + 1) ^ 2 ∧ (y (n + 1) : ℤ) = P (n + 1) * H (n + 1))
  | 0 => by
    simp only [x, y, Pell.xn_zero, Pell.yn_zero, H, P]
    norm_num
  | n + 1 => by
    obtain ⟨⟨x0, y0⟩, ⟨x1, y1⟩⟩ := xy_eq n
    refine ⟨⟨x1, y1⟩, ?_, ?_⟩
    · have e : (x (n + 2) : ℤ) + x n = 2 * 3 * x (n + 1) := by exact_mod_cast Pell.xn_succ_succ _ n
      rw [H_succ_succ, P_succ_succ]
      rw [H_succ] at x1
      unfold H at x0
      linear_combination e + 6 * x1 - x0
    · have e : (y (n + 2) : ℤ) + y n = 2 * 3 * y (n + 1) := by exact_mod_cast Pell.yn_succ_succ _ n
      rw [H_succ_succ, P_succ_succ]
      rw [H_succ] at y1
      unfold H at y0
      linear_combination e + 6 * y1 - y0

theorem x_sq (n : ℕ) : x n * x n = 8 * (y n * y n) + 1 := by
  have h : x n * x n - 8 * (y n * y n) = 1 := by
    have h := Pell.pell_eq one_lt_three n
    rwa [show (3 * 3 - 1 : ℕ) = 8 from rfl, Nat.mul_assoc] at h
  omega

theorem x_odd (n : ℕ) : x n % 2 = 1 := by
  have h := x_sq n
  rcases Nat.mod_two_eq_zero_or_one (x n) with e | e
  · have : (x n * x n) % 2 = 0 := by rw [Nat.mul_mod, e]
    omega
  · exact e

/-- `N = (x - 1) / 2`: the `n`-th `N` whose triangular number is a square. -/
def N (n : ℕ) : ℕ := (x n - 1) / 2

theorem two_N (n : ℕ) : 2 * N n + 1 = x n := by
  have := x_odd n; unfold N; omega

theorem N_strictMono : StrictMono N := fun i j hij => by
  have h : x i < x j := Pell.strictMono_x one_lt_three hij
  have := two_N i; have := two_N j
  omega

/-- `N (N + 1) = 2 m^2` is Pell's equation `(2N + 1)^2 = 8 m^2 + 1`. -/
theorem pair_iff (n m : ℕ) : n * (n + 1) / 2 = m ^ 2 ↔ (2 * n + 1) * (2 * n + 1) = 8 * (m * m) + 1 := by
  have ev : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
  obtain ⟨t, ht⟩ := ev
  rw [ht, Nat.mul_div_cancel_left _ (by decide)]
  constructor
  · intro h
    have : n * (n + 1) = 2 * (m * m) := by rw [ht, h, sq]
    nlinarith
  · intro h
    have : n * (n + 1) = 2 * (m * m) := by nlinarith
    rw [sq]; omega

/-- Every square-triangular pair is a Pell solution. -/
theorem pair_is_pell {n m : ℕ} (h : n * (n + 1) / 2 = m ^ 2) : ∃ k, n = N k ∧ m = y k := by
  have e := (pair_iff n m).1 h
  have hp : (2 * n + 1) * (2 * n + 1) - (3 * 3 - 1) * m * m = 1 := by
    have : (3 * 3 - 1 : ℕ) = 8 := rfl
    rw [this, Nat.mul_assoc]; omega
  obtain ⟨k, hx, hy⟩ := Pell.eq_pell one_lt_three hp
  refine ⟨k, ?_, hy⟩
  have := two_N k
  have : x k = 2 * n + 1 := hx.symm
  omega

theorem pell_is_pair (k : ℕ) : N k * (N k + 1) / 2 = y k ^ 2 := by
  rw [pair_iff, two_N]; exact x_sq k

theorem range_N : Set.range N = {n | TriangularIsSquare n} := by
  ext n
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨y k, pell_is_pair k⟩
  · rintro ⟨m, h⟩; obtain ⟨k, rfl, -⟩ := pair_is_pell h; exact ⟨k, rfl⟩

theorem range_y : Set.range y = {m | SquareIsTriangular m} := by
  ext m
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨N k, pell_is_pair k⟩
  · rintro ⟨n, h⟩; obtain ⟨k, -, rfl⟩ := pair_is_pell h; exact ⟨k, rfl⟩

/-- A strictly increasing list of exactly the solutions is `N` (or `y`): there is only one. -/
theorem enum_eq {b f : ℕ → ℕ} (hb : StrictMono b) (hf : StrictMono f) (h : Set.range b = Set.range f) :
    b = f :=
  (hb.range_inj_of_wellFoundedLT hf).1 h

/-! ## The gcd -/

/-- `N` and `m` in the Pell numbers: `N = 2 P^2` at even places and `N = H^2` at odd ones. -/
theorem N_eq (n : ℕ) : (N n : ℤ) = if n % 2 = 0 then P n * (2 * P n) else H n * H n := by
  have hx := (xy_eq n).1.1
  have c := cassini n
  have two : (2 * N n + 1 : ℤ) = x n := by exact_mod_cast two_N n
  rcases Nat.mod_two_eq_zero_or_one n with e | e
  · rw [(Nat.even_iff.mpr e).neg_one_pow] at c
    split
    · linarith
    · omega
  · rw [(Nat.odd_iff.mpr e).neg_one_pow] at c
    split
    · omega
    · linarith

theorem y_eq (n : ℕ) : (y n : ℤ) = P n * H n := (xy_eq n).1.2

/-- The gcd of the `n`-th pair is `P n` at even places and `H n` at odd ones, because `2 P` and `H`
share no factor (`H^2 - 2 P^2 = 1`), nor do `H` and `P` (`H^2 - 2 P^2 = -1`). -/
theorem gcd_eq (n : ℕ) : (Nat.gcd (N n) (y n) : ℤ) = if n % 2 = 0 then P n else H n := by
  rw [← Int.gcd_natCast_natCast, N_eq, y_eq]
  have c := cassini n
  rcases Nat.mod_two_eq_zero_or_one n with e | e
  · rw [(Nat.even_iff.mpr e).neg_one_pow] at c
    simp only [e, ↓reduceIte]
    have cop : Int.gcd (2 * P n) (H n) = 1 :=
      Int.isCoprime_iff_gcd_eq_one.mp ⟨-P n, H n, by linear_combination c⟩
    rw [Int.gcd_mul_left, cop, mul_one, Int.natAbs_of_nonneg (P_nonneg n)]
  · rw [(Nat.odd_iff.mpr e).neg_one_pow] at c
    simp only [e, one_ne_zero, ↓reduceIte]
    have cop : Int.gcd (H n) (P n) = 1 :=
      Int.isCoprime_iff_gcd_eq_one.mp ⟨-H n, 2 * P n, by linear_combination -c⟩
    rw [mul_comm (P n), Int.gcd_mul_left, cop, mul_one, Int.natAbs_of_nonneg (H_nonneg n)]

/-- **The conjecture in OEIS A084068** (Joseph A. Stocke, July 2025): `a(n)` is the gcd of
`A001108(n)` and `A001109(n)`. Here `a` is any sequence meeting A084068's definition, and `b` and
`c` list, in increasing order, the `N` whose triangular number is a square and the `m` whose square
is triangular, as A001108 and A001109 define them. -/
theorem a084068_conjecture (a : ℕ → ℤ) (b c : ℕ → ℕ) (ha : IsA084068 a)
    (hb : StrictMono b) (hb' : Set.range b = {k | TriangularIsSquare k})
    (hc : StrictMono c) (hc' : Set.range c = {m | SquareIsTriangular m}) :
    ∀ n, 1 ≤ n → a n = (Nat.gcd (b n) (c n) : ℤ) := by
  have eb : b = N := enum_eq hb N_strictMono (hb'.trans range_N.symm)
  have ec : c = y := enum_eq hc (Pell.strictMono_y one_lt_three) (hc'.trans range_y.symm)
  intro n hn
  rw [eq_a ha n hn, a_eq, eb, ec, gcd_eq]

end SemagramMathlib.A084068

end
