/-
Greedy sequences whose running averages lie in a set, from the OEIS: each term is the least number
not used before that keeps the average of the terms so far in the set. OEIS data is CC BY-SA 4.0.
- A249265 and A248982 (averages are Fibonacci numbers, from 0 and from 1): the closed forms and the
  recurrences conjectured in both entries, proved.
- `not_fib`: `fib (n + 2) + c * fib (n + 1)` is never a Fibonacci number when `2 ≤ c < fib (n + 2)`.
  Its case `c = 2n` is Fried's Conjecture 2 (arXiv:2410.07237), which the closed forms need.
- A245621 (averages are cubes): its conjecture holds exactly when `7n^3 - 9n^2 + 5n - 1` is never a
  cube for `n ≥ 1`, a Diophantine question this file does not settle.
- A249264 (averages are triangular numbers): its conjecture is false. The formulas hold up to place
  985, and `a(986) = 608855`.
- `exists_greedy`: a greedy sequence exists whenever the set is unbounded. The statements for A245621
  and A249264 include it; for A249265 and A248982, `form_isGreedy` gives one.
All four were also worked on lefttosolve.com in November 2026, in Lean with Mathlib: A249265, A248982
and A249264 settled; A245621 reduced, with the rest claimed by a computer-assisted proof not yet in
Lean. The semagrams say what each adds here.
Semagrams: a249265, a248982, a245621, a249264 (facts).
-/

namespace Semagram.Greedy

/-- The Fibonacci numbers: 0, 1, 1, 2, 3, 5, 8, ... -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

theorem fib_add_two (n : Nat) : fib (n + 2) = fib n + fib (n + 1) := rfl

theorem fib_pos : ∀ n, 0 < n → 0 < fib n
  | 1, _ => by decide
  | n + 2, _ => by
    have := fib_pos (n + 1) (by omega)
    rw [fib_add_two]; omega

theorem fib_le_succ (n : Nat) : fib n ≤ fib (n + 1) := by
  cases n with
  | zero => decide
  | succ n => rw [fib_add_two]; omega

theorem fib_mono {m n : Nat} (h : m ≤ n) : fib m ≤ fib n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (fib_le_succ _)

theorem fib_lt_succ {n : Nat} (h : 2 ≤ n) : fib n < fib (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have := fib_pos (k + 1) (by omega)
  have h := fib_add_two (k + 1)
  rw [show k + 1 + 2 = k + 2 + 1 by omega, show k + 1 + 1 = k + 2 by omega] at h
  omega

theorem fib_strict {m n : Nat} (hm : 2 ≤ m) (h : m < n) : fib m < fib n :=
  Nat.lt_of_lt_of_le (fib_lt_succ hm) (fib_mono h)

/-- Above `fib (n + 1)` the next Fibonacci number is `fib (n + 2)`: none lies between them. -/
theorem fib_gap {k n : Nat} (h : fib (n + 1) < fib k) : fib (n + 2) ≤ fib k := by
  by_cases hk : n + 2 ≤ k
  · exact fib_mono hk
  · have := fib_mono (show k ≤ n + 1 by omega); omega

/-- The addition formula. -/
theorem fib_add (m n : Nat) : fib (m + n + 1) = fib (m + 1) * fib (n + 1) + fib m * fib n := by
  induction m generalizing n with
  | zero => simp [fib]
  | succ m ih =>
    have h := ih (n + 1)
    rw [show m + 1 + n + 1 = m + (n + 1) + 1 by omega, h, show m + 1 + 1 = m + 2 by omega,
      fib_add_two m, show n + 1 + 1 = n + 2 by omega, fib_add_two n]
    grind

/-- Neighbouring Fibonacci numbers share no factor. -/
theorem fib_coprime (n : Nat) : Nat.Coprime (fib (n + 1)) (fib (n + 2)) := by
  induction n with
  | zero => decide
  | succ n ih =>
    unfold Nat.Coprime at *
    rw [show n + 1 + 2 = (n + 1) + 2 by omega, fib_add_two (n + 1), Nat.gcd_add_self_right,
      Nat.gcd_comm]
    exact ih

/-- The heart of it: `fib (n + 2) + c * fib (n + 1)` is never a Fibonacci number when
`2 ≤ c < fib (n + 2)`. Were it `fib m`, the addition formula and coprimality would make
`fib (n + 2)` divide `c` minus a Fibonacci number, which is too small to be divisible. -/
theorem not_fib {n c : Nat} (h2 : 2 ≤ c) (hc : c < fib (n + 2)) (m : Nat) :
    fib m ≠ fib (n + 2) + c * fib (n + 1) := by
  intro h
  have hpos := fib_pos (n + 1) (by omega)
  have hm : n + 3 ≤ m := by
    by_cases hm : n + 3 ≤ m
    · exact hm
    · have := fib_mono (show m ≤ n + 2 by omega)
      have : 0 < c * fib (n + 1) := Nat.mul_pos (by omega) hpos
      omega
  obtain ⟨d, rfl⟩ : ∃ d, m = (n + 1) + (d + 1) + 1 := ⟨m - n - 3, by omega⟩
  rw [fib_add, show n + 1 + 1 = n + 2 by omega, show d + 1 + 1 = d + 2 by omega] at h
  -- h : F2 * D + F1 * D' = F2 + c * F1
  have hD : 0 < fib (d + 2) := fib_pos (d + 2) (by omega)
  have hDD : fib (d + 1) ≤ fib (d + 2) := fib_le_succ (d + 1)
  have key : fib (n + 2) * (fib (d + 2) - 1) = fib (n + 1) * (c - fib (d + 1)) := by
    rw [Nat.mul_sub_one, Nat.mul_sub, Nat.mul_comm (fib (n + 1)) c]
    omega
  have hdvd : fib (n + 1) ∣ fib (d + 2) - 1 :=
    (fib_coprime n).dvd_of_dvd_mul_left ⟨c - fib (d + 1), key⟩
  obtain ⟨t, ht⟩ := hdvd
  rw [ht, Nat.mul_left_comm] at key
  have key := Nat.eq_of_mul_eq_mul_left hpos key
  cases t with
  | zero =>
    -- fib (d + 2) = 1, so c = fib (d + 1) ≤ 1
    have : c - fib (d + 1) = 0 := by rw [← key]; simp
    have h1 : fib (d + 2) = 1 := by simp at ht; omega
    omega
  | succ t =>
    have : fib (n + 2) ≤ fib (n + 2) * (t + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega

/-- `fib i` is at least `i - 1`. -/
theorem le_fib : ∀ i, i ≤ fib i + 1
  | 0 => by decide
  | 1 => by decide
  | i + 2 => by
    have h1 := le_fib (i + 1)
    have h0 := le_fib i
    have : 0 < i → 0 < fib i := fib_pos i
    have := fib_pos (i + 1) (by omega)
    have : fib (i + 2) = fib i + fib (i + 1) := fib_add_two i
    omega

/-- `v` is a Fibonacci number. -/
def IsFib (v : Nat) : Prop := ∃ i, fib i = v

instance : DecidablePred IsFib := fun v =>
  decidable_of_iff (∃ i, i < v + 2 ∧ fib i = v)
    ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, by have := le_fib i; omega, h⟩⟩

/-- No Fibonacci number lies strictly between two neighbouring ones. -/
theorem not_fib_between {n v : Nat} (h1 : fib (n + 1) < v) (h2 : v < fib (n + 2)) : ¬ IsFib v := by
  rintro ⟨m, rfl⟩
  have := fib_gap h1
  omega

/-! ### Greedy sequences -/

/-- The sum of the first `n` terms, `a 1 + ... + a n`. -/
def total (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => total a n + a (n + 1)

/-- `x` is one of the terms before term `n`. -/
def Used (a : Nat → Nat) (n x : Nat) : Prop := ∃ k, k < n ∧ 1 ≤ k ∧ a k = x

instance (a : Nat → Nat) (n x : Nat) : Decidable (Used a n x) :=
  inferInstanceAs (Decidable (∃ k, k < n ∧ 1 ≤ k ∧ a k = x))

/-- With `x` as term `n`, the average of the first `n` terms lies in `P`. -/
def Fits (P : Nat → Prop) (a : Nat → Nat) (n x : Nat) : Prop :=
  ∃ v, P v ∧ total a (n - 1) + x = n * v

/-- The greedy sequence of distinct numbers, each at least `lo`, whose running averages lie in
`P`: each term is the least number not used before that keeps the average in `P`. The OEIS
words it "distinct least numbers such that the average of the first n terms is ...". -/
def IsGreedy (P : Nat → Prop) (lo : Nat) (a : Nat → Nat) : Prop :=
  ∀ n, 1 ≤ n → lo ≤ a n ∧ ¬ Used a n (a n) ∧ Fits P a n (a n) ∧
    ∀ x, lo ≤ x → x < a n → Used a n x ∨ ¬ Fits P a n x

/-- A term is pinned by a candidate that fits and is unused, when nothing unused below it fits. -/
theorem pin {P : Nat → Prop} {lo : Nat} {a : Nat → Nat} {n c : Nat} (g : IsGreedy P lo a)
    (hn : 1 ≤ n) (hlo : lo ≤ c) (hfree : ¬ Used a n c) (hfit : Fits P a n c)
    (hbelow : ∀ x, x < c → lo ≤ x → ¬ Used a n x → ¬ Fits P a n x) : a n = c := by
  obtain ⟨h1, h2, h3, h4⟩ := g n hn
  rcases Nat.lt_trichotomy (a n) c with h | h | h
  · exact absurd h3 (hbelow _ h h1 h2)
  · exact h
  · rcases h4 c hlo h with h' | h'
    · exact absurd h' hfree
    · exact absurd hfit h'

theorem total_congr {a b : Nat → Nat} {n : Nat} (h : ∀ k, 1 ≤ k → k ≤ n → a k = b k) :
    total a n = total b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total]
    rw [ih (fun k h1 h2 => h k h1 (by omega)), h (n + 1) (by omega) (Nat.le_refl _)]

theorem used_congr {a b : Nat → Nat} {n x : Nat} (h : ∀ k, 1 ≤ k → k < n → a k = b k) :
    Used a n x ↔ Used b n x := by
  constructor
  · rintro ⟨k, hk, h1, rfl⟩; exact ⟨k, hk, h1, (h k h1 hk).symm⟩
  · rintro ⟨k, hk, h1, rfl⟩; exact ⟨k, hk, h1, h k h1 hk⟩

theorem fits_congr {P : Nat → Prop} {a b : Nat → Nat} {n x : Nat}
    (h : ∀ k, 1 ≤ k → k < n → a k = b k) : Fits P a n x ↔ Fits P b n x := by
  unfold Fits
  rw [total_congr (fun k h1 h2 => h k h1 (by omega))]

/-- For a step `n ≥ 1` the average is at most the total, so the search for it is finite. -/
theorem fits_iff {P : Nat → Prop} {a : Nat → Nat} {n x : Nat} (hn : 1 ≤ n) :
    Fits P a n x ↔ ∃ v, v < total a (n - 1) + x + 1 ∧ total a (n - 1) + x = n * v ∧ P v := by
  constructor
  · rintro ⟨v, hv, he⟩
    refine ⟨v, ?_, he, hv⟩
    have : v ≤ n * v := Nat.le_mul_of_pos_left v hn
    omega
  · rintro ⟨v, _, he, hv⟩; exact ⟨v, hv, he⟩

theorem total_succ (a : Nat → Nat) (n : Nat) : total a (n + 1) = total a n + a (n + 1) := rfl

/-! ### Greedy sequences exist -/

/-- A least witness, by strong induction. -/
theorem exists_least {p : Nat → Prop} (h : ∃ x, p x) : ∃ x, p x ∧ ∀ y, y < x → ¬ p y := by
  obtain ⟨x, hx⟩ := h
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hy : ∃ y, y < x ∧ p y
    · obtain ⟨y, hlt, hpy⟩ := hy
      exact ih y hlt hpy
    · exact ⟨x, hx, fun y hlt hpy => hy ⟨y, hlt, hpy⟩⟩

theorem term_le_total (a : Nat → Nat) {k n : Nat} (h1 : 1 ≤ k) (h2 : k ≤ n) : a k ≤ total a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total_succ]
    by_cases hk : k = n + 1
    · subst hk; omega
    · have := ih (by omega); omega

/-- What the greedy rule allows as term `n`, after the terms of `a`. -/
def Allowed (P : Nat → Prop) (lo : Nat) (a : Nat → Nat) (n x : Nat) : Prop :=
  lo ≤ x ∧ ¬ Used a n x ∧ Fits P a n x

/-- Some term is always allowed when `P` has arbitrarily large members: take one so large that
the term it needs is bigger than every term so far. -/
theorem allowed_exists {P : Nat → Prop} (hP : ∀ N, ∃ v, N ≤ v ∧ P v) (lo : Nat) (a : Nat → Nat)
    (n : Nat) : ∃ x, Allowed P lo a (n + 1) x := by
  obtain ⟨v, hv, hpv⟩ := hP (2 * total a n + lo + 1)
  have hle : v ≤ (n + 1) * v := Nat.le_mul_of_pos_left v (by omega)
  refine ⟨(n + 1) * v - total a n, by omega, ?_, v, hpv, by rw [Nat.add_sub_cancel]; omega⟩
  rintro ⟨k, hk, h1, he⟩
  have := term_le_total a h1 (show k ≤ n by omega)
  omega

/-- The term the greedy rule picks at place `n + 1`, after the terms of `a`. -/
noncomputable def pick {P : Nat → Prop} (hP : ∀ N, ∃ v, N ≤ v ∧ P v) (lo : Nat) (a : Nat → Nat)
    (n : Nat) : Nat :=
  Classical.choose (exists_least (allowed_exists hP lo a n))

theorem pick_spec {P : Nat → Prop} (hP : ∀ N, ∃ v, N ≤ v ∧ P v) (lo : Nat) (a : Nat → Nat) (n : Nat) :
    Allowed P lo a (n + 1) (pick hP lo a n) ∧
      ∀ y, y < pick hP lo a n → ¬ Allowed P lo a (n + 1) y :=
  Classical.choose_spec (exists_least (allowed_exists hP lo a n))

/-- The first `n` greedy terms, and zero after them. -/
noncomputable def greedyUpTo {P : Nat → Prop} (hP : ∀ N, ∃ v, N ≤ v ∧ P v) (lo : Nat) :
    Nat → Nat → Nat
  | 0 => fun _ => 0
  | n + 1 => fun k => if k = n + 1 then pick hP lo (greedyUpTo hP lo n) n else greedyUpTo hP lo n k

theorem greedyUpTo_stable {P : Nat → Prop} (hP : ∀ N, ∃ v, N ≤ v ∧ P v) (lo : Nat) :
    ∀ n k, k ≤ n → greedyUpTo hP lo n k = greedyUpTo hP lo k k := by
  intro n
  induction n with
  | zero => intro k hk; rw [show k = 0 by omega]
  | succ n ih =>
    intro k hk
    by_cases h : k = n + 1
    · subst h; rfl
    · simp only [greedyUpTo, h, ite_false]
      exact ih k (by omega)

/-- When `P` has arbitrarily large members, a greedy sequence exists. So a statement about every
greedy sequence is about at least one. -/
theorem exists_greedy {P : Nat → Prop} (hP : ∀ N, ∃ v, N ≤ v ∧ P v) (lo : Nat) :
    ∃ a, IsGreedy P lo a := by
  refine ⟨fun k => greedyUpTo hP lo k k, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hb : ∀ k, 1 ≤ k → k < m + 1 →
      greedyUpTo hP lo m k = (fun k => greedyUpTo hP lo k k) k :=
    fun k _ h2 => greedyUpTo_stable hP lo m k (by omega)
  have he : (fun k => greedyUpTo hP lo k k) (m + 1) = pick hP lo (greedyUpTo hP lo m) m := by
    simp [greedyUpTo]
  obtain ⟨⟨hlo, hfree, hfit⟩, hmin⟩ := pick_spec hP lo (greedyUpTo hP lo m) m
  rw [he]
  refine ⟨hlo, ?_, ?_, ?_⟩
  · rw [← used_congr hb]; exact hfree
  · rw [← fits_congr hb]; exact hfit
  · intro x hx hlt
    rw [← used_congr hb, ← fits_congr hb]
    by_cases hu : Used (greedyUpTo hP lo m) (m + 1) x
    · exact Or.inl hu
    · exact Or.inr fun hf => hmin x hlt ⟨hx, hu, hf⟩

theorem fib_succ_le_two_mul {i : Nat} (hi : 1 ≤ i) : fib (i + 1) ≤ 2 * fib i := by
  obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
  have := fib_le_succ l
  have h : fib (l + 1 + 1) = fib l + fib (l + 1) := fib_add_two l
  omega

theorem fib_succ_lt {i k : Nat} (hi : 1 ≤ i) (hk : 3 ≤ k) : fib (i + 1) < k * fib i := by
  have := fib_succ_le_two_mul hi
  have := fib_pos i (by omega)
  have : 3 * fib i ≤ k * fib i := Nat.mul_le_mul_right _ hk
  omega

theorem lin_lt_fib (l : Nat) (hl : 5 ≤ l) : 2 * l + 2 < fib (l + 2) := by
  obtain ⟨d, rfl⟩ : ∃ d, l = d + 5 := ⟨l - 5, by omega⟩
  clear hl
  induction d with
  | zero => decide
  | succ d ih =>
    have h : fib (d + 8) = fib (d + 6) + fib (d + 7) := fib_add_two (d + 6)
    have h2 := fib_mono (show 3 ≤ d + 6 by omega)
    have : fib 3 = 2 := by decide
    rw [show d + 1 + 5 + 2 = d + 8 by omega]
    rw [show d + 5 + 2 = d + 7 by omega] at ih
    omega

theorem fib_rec4 (l : Nat) : fib (l + 4) + 2 * fib (l + 1) + fib l = 2 * fib (l + 3) + fib (l + 2) := by
  have h2 : fib (l + 2) = fib l + fib (l + 1) := fib_add_two l
  have h3 : fib (l + 3) = fib (l + 1) + fib (l + 2) := fib_add_two (l + 1)
  have h4 : fib (l + 4) = fib (l + 2) + fib (l + 3) := fib_add_two (l + 2)
  omega

/-! ### A249265: the averages are Fibonacci numbers -/

namespace A249265

/-- The even terms: `fib (i + 2) + (2 i + 2) fib (i + 1)`. -/
def evenTerm (i : Nat) : Nat := fib (i + 2) + (2 * i + 2) * fib (i + 1)

/-- The terms of A249265, as `terms` proves them to be: seven to start, then
Fibonacci numbers at the odd places and `evenTerm` at the even ones. -/
def form (k : Nat) : Nat :=
  if k ≤ 7 then [0, 0, 2, 1, 5, 7, 3, 17].getD k 0
  else if k % 2 = 1 then fib (k / 2 + 2) else evenTerm (k / 2 - 1)

theorem base_free : ∀ k, k < 9 → 1 ≤ k → ¬ Used form k (form k) := by decide

theorem base_fit : ∀ k, k < 9 → 1 ≤ k →
    ∃ v, v < total form (k - 1) + form k + 1 ∧ total form (k - 1) + form k = k * v ∧ IsFib v := by
  decide

theorem base_below : ∀ k, k < 9 → ∀ x, x < form k → ¬ Used form k x →
    ¬ ∃ v, v < total form (k - 1) + x + 1 ∧ total form (k - 1) + x = k * v ∧ IsFib v := by
  decide

theorem form_odd {i : Nat} (h : 4 ≤ i) : form (2 * i + 1) = fib (i + 2) := by
  unfold form
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 2; omega

theorem form_even {i : Nat} (h : 3 ≤ i) : form (2 * i + 2) = evenTerm i := by
  unfold form
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1; omega

theorem form_small : ∀ j, j < 8 → form j < 8 ∨ form j = 17 := by decide

theorem form_cases (j : Nat) (h : 8 ≤ j) :
    (∃ l, 4 ≤ l ∧ j = 2 * l + 1 ∧ form j = fib (l + 2)) ∨
    (∃ l, 3 ≤ l ∧ j = 2 * l + 2 ∧ form j = evenTerm l) := by
  obtain ⟨l, hl | hl⟩ : ∃ l, j = 2 * l + 1 ∨ j = 2 * l + 2 := ⟨(j - 1) / 2, by omega⟩
  · subst hl; exact Or.inl ⟨l, by omega, rfl, form_odd (by omega)⟩
  · subst hl; exact Or.inr ⟨l, by omega, rfl, form_even (by omega)⟩

theorem total_step {j : Nat} (hj : 3 ≤ j) (h : total form (2 * j + 2) = (2 * j + 2) * fib (j + 3)) :
    total form (2 * j + 3) = (2 * j + 3) * fib (j + 3) ∧
      total form (2 * j + 4) = (2 * j + 4) * fib (j + 4) := by
  have h3 : total form (2 * j + 3) = (2 * j + 3) * fib (j + 3) := by
    have := total_succ form (2 * j + 2)
    rw [show 2 * j + 2 + 1 = 2 * (j + 1) + 1 by omega, form_odd (by omega), h] at this
    rw [show 2 * j + 3 = 2 * (j + 1) + 1 by omega, this, show j + 1 + 2 = j + 3 by omega]
    grind
  refine ⟨h3, ?_⟩
  have := total_succ form (2 * j + 3)
  rw [show 2 * j + 3 + 1 = 2 * (j + 1) + 2 by omega, form_even (by omega), h3] at this
  rw [show 2 * j + 4 = 2 * (j + 1) + 2 by omega, this]
  have e : fib (j + 4) = fib (j + 2) + fib (j + 3) := fib_add_two (j + 2)
  unfold evenTerm
  rw [show j + 1 + 2 = j + 3 by omega, show j + 1 + 1 = j + 2 by omega, e]
  grind

theorem total_form (j : Nat) (hj : 3 ≤ j) :
    total form (2 * j + 1) = (2 * j + 1) * fib (j + 2) ∧
      total form (2 * j + 2) = (2 * j + 2) * fib (j + 3) := by
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 3 := ⟨j - 3, by omega⟩
  clear hj
  induction d with
  | zero => decide
  | succ d ih =>
    have := total_step (j := d + 3) (by omega) ih.2
    rw [show 2 * (d + 1 + 3) + 1 = 2 * (d + 3) + 3 by omega, show d + 1 + 3 + 2 = d + 3 + 3 by omega,
      show 2 * (d + 1 + 3) + 2 = 2 * (d + 3) + 4 by omega, show d + 1 + 3 + 3 = d + 3 + 4 by omega]
    exact this

theorem total_even {i : Nat} (h : 4 ≤ i) : total form (2 * i) = 2 * i * fib (i + 2) := by
  have := (total_form (i - 1) (by omega)).2
  rw [show 2 * (i - 1) + 2 = 2 * i by omega, show i - 1 + 3 = i + 2 by omega] at this
  exact this

theorem evenTerm_not_fib {l : Nat} (hl : 3 ≤ l) : ¬ IsFib (evenTerm l) := by
  by_cases h3 : l = 3
  · subst h3; exact not_fib_between (n := 7) (by decide) (by decide)
  by_cases h4 : l = 4
  · subst h4; exact not_fib_between (n := 9) (by decide) (by decide)
  rintro ⟨m, hm⟩
  exact not_fib (n := l) (c := 2 * l + 2) (by omega) (lin_lt_fib l (by omega)) m hm

theorem evenTerm_lt_succ (l : Nat) : evenTerm l < evenTerm (l + 1) := by
  unfold evenTerm
  have h1 := fib_le_succ (l + 2)
  have h2 : (2 * l + 2) * fib (l + 1) ≤ (2 * l + 2) * fib (l + 2) :=
    Nat.mul_le_mul_left _ (fib_le_succ (l + 1))
  have h3 := fib_pos (l + 2) (by omega)
  have h4 : (2 * (l + 1) + 2) * fib (l + 1 + 1) = (2 * l + 2) * fib (l + 2) + 2 * fib (l + 2) := by
    rw [show 2 * (l + 1) + 2 = (2 * l + 2) + 2 by omega, Nat.add_mul]
  rw [h4, show l + 1 + 2 = l + 2 + 1 by omega]
  omega

theorem evenTerm_strict {l i : Nat} (h : l < i) : evenTerm l < evenTerm i := by
  induction h with
  | refl => exact evenTerm_lt_succ l
  | step _ ih => exact Nat.lt_trans ih (evenTerm_lt_succ _)

theorem evenTerm_ge {i : Nat} (h : 3 ≤ i) : 29 ≤ evenTerm i := by
  unfold evenTerm
  have h1 := fib_mono (show 5 ≤ i + 2 by omega)
  have h2 : 8 * 3 ≤ (2 * i + 2) * fib (i + 1) :=
    Nat.mul_le_mul (by omega) (Nat.le_trans (by decide) (fib_mono (show 4 ≤ i + 1 by omega)))
  have : fib 5 = 5 := by decide
  omega

/-! The steps past the first eight: an odd step adds the next Fibonacci number, an even step
lifts the average to the next one. -/

theorem odd_fit {i : Nat} (h : 4 ≤ i) : Fits IsFib form (2 * i + 1) (form (2 * i + 1)) := by
  refine ⟨fib (i + 2), ⟨i + 2, rfl⟩, ?_⟩
  rw [form_odd h, Nat.add_sub_cancel, total_even h, Nat.add_mul, Nat.one_mul]

theorem odd_below {i x : Nat} (h : 4 ≤ i) (hx : x < form (2 * i + 1)) :
    ¬ Fits IsFib form (2 * i + 1) x := by
  rw [form_odd h] at hx
  rintro ⟨v, ⟨m, rfl⟩, he⟩
  rw [Nat.add_sub_cancel, total_even h] at he
  have hup : fib m < fib (i + 2) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 * i + 1)
    simp only [Nat.add_mul, Nat.one_mul] at he ⊢
    omega
  have hlow : fib (i + 1) < fib m := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 * i + 1)
    have hs := fib_succ_lt (i := i) (k := 2 * i) (by omega) (by omega)
    rw [fib_add_two i] at he
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul] at he ⊢
    omega
  have := fib_gap hlow
  omega

theorem odd_free {i : Nat} (h : 4 ≤ i) : ¬ Used form (2 * i + 1) (form (2 * i + 1)) := by
  rw [form_odd h]
  rintro ⟨j, hj, h1, he⟩
  by_cases hj8 : j < 8
  · have h8 : fib 6 ≤ fib (i + 2) := fib_mono (by omega)
    have : fib 6 = 8 := by decide
    rcases form_small j hj8 with hs | hs
    · omega
    · exact not_fib_between (n := 6) (v := 17) (by decide) (by decide) ⟨i + 2, by omega⟩
  · rcases form_cases j (by omega) with ⟨l, hl, rfl, hf⟩ | ⟨l, hl, rfl, hf⟩
    · have := fib_strict (m := l + 2) (n := i + 2) (by omega) (by omega)
      omega
    · exact evenTerm_not_fib hl ⟨i + 2, by rw [← hf, he]⟩

theorem even_fit {i : Nat} (h : 4 ≤ i) : Fits IsFib form (2 * i + 2) (form (2 * i + 2)) := by
  refine ⟨fib (i + 3), ⟨i + 3, rfl⟩, ?_⟩
  rw [form_even (by omega), show 2 * i + 2 - 1 = 2 * i + 1 by omega, (total_form i (by omega)).1]
  have e : fib (i + 3) = fib (i + 1) + fib (i + 2) := fib_add_two (i + 1)
  unfold evenTerm
  rw [e]
  grind

theorem even_below {i x : Nat} (h : 4 ≤ i) (hx : x < form (2 * i + 2))
    (hu : ¬ Used form (2 * i + 2) x) : ¬ Fits IsFib form (2 * i + 2) x := by
  rw [form_even (by omega)] at hx
  rintro ⟨v, ⟨m, rfl⟩, he⟩
  rw [show 2 * i + 2 - 1 = 2 * i + 1 by omega, (total_form i (by omega)).1] at he
  have e : fib (i + 3) = fib (i + 1) + fib (i + 2) := fib_add_two (i + 1)
  have hup : fib m < fib (i + 3) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 * i + 2)
    unfold evenTerm at hx
    rw [e]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul] at he hx ⊢
    omega
  have hlow : fib (i + 1) < fib m := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 * i + 2)
    have hs := fib_succ_lt (i := i) (k := 2 * i + 1) (by omega) (by omega)
    rw [fib_add_two i] at he
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul] at he hs ⊢
    omega
  have hge := fib_gap hlow
  have heq : fib m = fib (i + 2) := by
    by_cases hgt : fib (i + 2) < fib m
    · have := fib_gap (n := i + 1) hgt
      rw [show i + 1 + 2 = i + 3 by omega] at this
      omega
    · omega
  rw [heq] at he
  have hx2 : x = fib (i + 2) := by
    simp only [Nat.add_mul, Nat.one_mul] at he
    omega
  exact hu ⟨2 * i + 1, by omega, by omega, by rw [form_odd h, hx2]⟩

theorem even_free {i : Nat} (h : 4 ≤ i) : ¬ Used form (2 * i + 2) (form (2 * i + 2)) := by
  rw [form_even (by omega)]
  rintro ⟨j, hj, h1, he⟩
  by_cases hj8 : j < 8
  · have := evenTerm_ge (i := i) (by omega)
    rcases form_small j hj8 with hs | hs <;> omega
  · rcases form_cases j (by omega) with ⟨l, hl, rfl, hf⟩ | ⟨l, hl, rfl, hf⟩
    · exact evenTerm_not_fib (l := i) (by omega) ⟨l + 2, by rw [← hf, he]⟩
    · have := evenTerm_strict (l := l) (i := i) (by omega)
      omega

/-! Every step, then the sequence itself. -/

theorem step_free {k : Nat} (hk : 1 ≤ k) : ¬ Used form k (form k) := by
  by_cases h9 : k < 9
  · exact base_free k h9 hk
  obtain ⟨i, rfl | rfl⟩ : ∃ i, k = 2 * i + 1 ∨ k = 2 * i + 2 := ⟨(k - 1) / 2, by omega⟩
  · exact odd_free (by omega)
  · exact even_free (by omega)

theorem step_fit {k : Nat} (hk : 1 ≤ k) : Fits IsFib form k (form k) := by
  by_cases h9 : k < 9
  · obtain ⟨v, hv⟩ := base_fit k h9 hk
    exact (fits_iff hk).2 ⟨v, hv⟩
  obtain ⟨i, rfl | rfl⟩ : ∃ i, k = 2 * i + 1 ∨ k = 2 * i + 2 := ⟨(k - 1) / 2, by omega⟩
  · exact odd_fit (by omega)
  · exact even_fit (by omega)

theorem step_below {k x : Nat} (hk : 1 ≤ k) (hx : x < form k) (hu : ¬ Used form k x) :
    ¬ Fits IsFib form k x := by
  by_cases h9 : k < 9
  · rw [fits_iff hk]; exact base_below k h9 x hx hu
  obtain ⟨i, rfl | rfl⟩ : ∃ i, k = 2 * i + 1 ∨ k = 2 * i + 2 := ⟨(k - 1) / 2, by omega⟩
  · exact odd_below (by omega) hx
  · exact even_below (by omega) hx hu

/-- Every sequence that meets the definition of A249265 is `form`. -/
theorem terms (a : Nat → Nat) (g : IsGreedy IsFib 0 a) : ∀ k, 1 ≤ k → a k = form k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    have hb : ∀ j, 1 ≤ j → j < k → a j = form j := fun j h1 h2 => ih j h2 h1
    apply pin g hk (Nat.zero_le _)
    · rw [used_congr hb]; exact step_free hk
    · rw [fits_congr hb]; exact step_fit hk
    · intro x hx _ hu
      rw [used_congr hb] at hu
      rw [fits_congr hb]
      exact step_below hk hx hu

/-- The entry's formula: for `n > 5`, `a(2n - 3) = F(n)`. -/
theorem odd_formula (a : Nat → Nat) (g : IsGreedy IsFib 0 a) (n : Nat) (h : 5 < n) :
    a (2 * n - 3) = fib n := by
  rw [terms a g _ (by omega), show 2 * n - 3 = 2 * (n - 2) + 1 by omega, form_odd (by omega),
    show n - 2 + 2 = n by omega]

/-- The even terms, which the entry does not give: for `n ≥ 4`, `a(2n) = F(n + 1) + 2n F(n)`. -/
theorem even_formula (a : Nat → Nat) (g : IsGreedy IsFib 0 a) (n : Nat) (h : 4 ≤ n) :
    a (2 * n) = fib (n + 1) + 2 * n * fib n := by
  rw [terms a g _ (by omega), show 2 * n = 2 * (n - 1) + 2 by omega, form_even (by omega)]
  unfold evenTerm
  rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega, show 2 * (n - 1) + 2 = 2 * n by omega]

theorem evenTerm_rec4 (l : Nat) :
    evenTerm (l + 4) + 2 * evenTerm (l + 1) + evenTerm l = 2 * evenTerm (l + 3) + evenTerm (l + 2) := by
  unfold evenTerm
  have h2 : fib (l + 2) = fib l + fib (l + 1) := fib_add_two l
  have h3 : fib (l + 3) = fib (l + 1) + fib (l + 2) := fib_add_two (l + 1)
  have h4 : fib (l + 4) = fib (l + 2) + fib (l + 3) := fib_add_two (l + 2)
  have h5 : fib (l + 5) = fib (l + 3) + fib (l + 4) := fib_add_two (l + 3)
  have h6 : fib (l + 6) = fib (l + 4) + fib (l + 5) := fib_add_two (l + 4)
  rw [show l + 4 + 2 = l + 6 by omega, show l + 4 + 1 = l + 5 by omega, show l + 1 + 2 = l + 3 by omega,
    show l + 1 + 1 = l + 2 by omega, show l + 3 + 2 = l + 5 by omega, show l + 3 + 1 = l + 4 by omega,
    show l + 2 + 2 = l + 4 by omega, show l + 2 + 1 = l + 3 by omega, h6, h5, h4, h3, h2]
  grind

theorem form_rec4 (n : Nat) (h : 15 < n) :
    form n + 2 * form (n - 6) + form (n - 8) = 2 * form (n - 2) + form (n - 4) := by
  obtain ⟨l, rfl | rfl⟩ : ∃ l, n = 2 * l + 17 ∨ n = 2 * l + 16 := ⟨(n - 16) / 2, by omega⟩
  · rw [show 2 * l + 17 = 2 * (l + 8) + 1 by omega, show 2 * (l + 8) + 1 - 6 = 2 * (l + 5) + 1 by omega,
      show 2 * (l + 8) + 1 - 8 = 2 * (l + 4) + 1 by omega, show 2 * (l + 8) + 1 - 2 = 2 * (l + 7) + 1 by omega,
      show 2 * (l + 8) + 1 - 4 = 2 * (l + 6) + 1 by omega]
    rw [form_odd (by omega), form_odd (by omega), form_odd (by omega), form_odd (by omega),
      form_odd (by omega)]
    have := fib_rec4 (l + 6)
    rw [show l + 6 + 4 = l + 8 + 2 by omega, show l + 6 + 1 = l + 5 + 2 by omega,
      show l + 6 + 3 = l + 7 + 2 by omega, show l + 6 + 2 = l + 6 + 2 by omega,
      show l + 6 = l + 4 + 2 by omega] at this
    omega
  · rw [show 2 * l + 16 = 2 * (l + 7) + 2 by omega, show 2 * (l + 7) + 2 - 6 = 2 * (l + 4) + 2 by omega,
      show 2 * (l + 7) + 2 - 8 = 2 * (l + 3) + 2 by omega, show 2 * (l + 7) + 2 - 2 = 2 * (l + 6) + 2 by omega,
      show 2 * (l + 7) + 2 - 4 = 2 * (l + 5) + 2 by omega]
    rw [form_even (by omega), form_even (by omega), form_even (by omega), form_even (by omega),
      form_even (by omega)]
    have := evenTerm_rec4 (l + 3)
    rw [show l + 3 + 4 = l + 7 by omega, show l + 3 + 1 = l + 4 by omega, show l + 3 + 3 = l + 6 by omega,
      show l + 3 + 2 = l + 5 by omega] at this
    omega

/-- The conjecture in A249265 (Colin Barker, 2014): `a(n) = 2a(n-2) + a(n-4) - 2a(n-6) - a(n-8)` for
`n > 15`, written without subtraction. -/
theorem conjecture (a : Nat → Nat) (g : IsGreedy IsFib 0 a) (n : Nat) (h : 15 < n) :
    a n + 2 * a (n - 6) + a (n - 8) = 2 * a (n - 2) + a (n - 4) := by
  have t := terms a g
  rw [t n (by omega), t (n - 6) (by omega), t (n - 8) (by omega), t (n - 2) (by omega), t (n - 4) (by omega)]
  exact form_rec4 n h

/-- The definition is met: `form` is a greedy sequence, so the theorems above are not vacuous. -/
theorem form_isGreedy : IsGreedy IsFib 0 form := by
  intro n hn
  refine ⟨Nat.zero_le _, step_free hn, step_fit hn, fun x _ hx => ?_⟩
  by_cases hu : Used form n x
  · exact Or.inl hu
  · exact Or.inr (step_below hn hx hu)

end A249265

/-- Fried's Conjecture 2 (arXiv:2410.07237, 2024): `F(n + 2) + 2n F(n + 1)` is never a Fibonacci
number when `n ≥ 1`. It is what the closed form of A248982 needed. -/
theorem fried_conjecture (n : Nat) (h : 1 ≤ n) : ¬ IsFib (fib (n + 2) + 2 * n * fib (n + 1)) := by
  by_cases h5 : 5 ≤ n
  · rintro ⟨m, hm⟩
    have := lin_lt_fib n h5
    exact not_fib (n := n) (c := 2 * n) (by omega) (by omega) m hm
  · obtain rfl | rfl | rfl | rfl : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    · exact not_fib_between (n := 3) (by decide) (by decide)
    · exact not_fib_between (n := 5) (by decide) (by decide)
    · exact not_fib_between (n := 7) (by decide) (by decide)
    · exact not_fib_between (n := 8) (by decide) (by decide)

/-! ### A248982: the same, from 1 -/

namespace A248982

/-- The even terms: `fib (j + 2) + 2 j fib (j + 1)`. -/
def evenTerm (j : Nat) : Nat := fib (j + 2) + 2 * j * fib (j + 1)

/-- The terms of A248982, as `terms` proves them to be: nine to start, then Fibonacci numbers at
the odd places and `evenTerm` at the even ones. -/
def form (k : Nat) : Nat :=
  if k ≤ 9 then [0, 1, 3, 2, 6, 13, 5, 26, 8, 53].getD k 0
  else if k % 2 = 1 then fib (k / 2 + 3) else evenTerm (k / 2)

theorem base_free : ∀ k, k < 10 → 1 ≤ k → ¬ Used form k (form k) := by decide

theorem base_fit : ∀ k, k < 10 → 1 ≤ k →
    ∃ v, v < total form (k - 1) + form k + 1 ∧ total form (k - 1) + form k = k * v ∧ IsFib v := by
  decide

theorem base_below' : ∀ k, k < 10 → ∀ x, x < form k → ¬ (1 ≤ x ∧ ¬ Used form k x ∧
    ∃ v, v < total form (k - 1) + x + 1 ∧ total form (k - 1) + x = k * v ∧ IsFib v) := by
  decide

theorem base_below (k : Nat) (hk : k < 10) (x : Nat) (hx : x < form k) (h1 : 1 ≤ x)
    (hu : ¬ Used form k x) :
    ¬ ∃ v, v < total form (k - 1) + x + 1 ∧ total form (k - 1) + x = k * v ∧ IsFib v :=
  fun he => base_below' k hk x hx ⟨h1, hu, he⟩

theorem base_pos : ∀ k, k < 10 → 1 ≤ k → 1 ≤ form k := by decide

theorem form_odd {j : Nat} (h : 5 ≤ j) : form (2 * j + 1) = fib (j + 3) := by
  unfold form
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 2; omega

theorem form_even {i : Nat} (h : 4 ≤ i) : form (2 * i + 2) = evenTerm (i + 1) := by
  unfold form
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1; omega

theorem form_small : ∀ j, j < 10 → form j < 21 ∨ form j = 26 ∨ form j = 53 := by decide

theorem form_cases (j : Nat) (h : 10 ≤ j) :
    (∃ l, 5 ≤ l ∧ j = 2 * l + 1 ∧ form j = fib (l + 3)) ∨
    (∃ l, 4 ≤ l ∧ j = 2 * l + 2 ∧ form j = evenTerm (l + 1)) := by
  obtain ⟨l, hl | hl⟩ : ∃ l, j = 2 * l + 1 ∨ j = 2 * l + 2 := ⟨(j - 1) / 2, by omega⟩
  · subst hl; exact Or.inl ⟨l, by omega, rfl, form_odd (by omega)⟩
  · subst hl; exact Or.inr ⟨l, by omega, rfl, form_even (by omega)⟩

theorem evenTerm_not_fib {l : Nat} (hl : 1 ≤ l) : ¬ IsFib (evenTerm l) := fried_conjecture l hl

theorem evenTerm_lt_succ (l : Nat) : evenTerm l < evenTerm (l + 1) := by
  unfold evenTerm
  have h1 := fib_le_succ (l + 2)
  have h2 : 2 * l * fib (l + 1) ≤ 2 * l * fib (l + 2) := Nat.mul_le_mul_left _ (fib_le_succ (l + 1))
  have h3 := fib_pos (l + 2) (by omega)
  have h4 : 2 * (l + 1) * fib (l + 1 + 1) = 2 * l * fib (l + 2) + 2 * fib (l + 2) := by
    rw [show 2 * (l + 1) = 2 * l + 2 by omega, Nat.add_mul]
  rw [h4, show l + 1 + 2 = l + 2 + 1 by omega]
  omega

theorem evenTerm_strict {l i : Nat} (h : l < i) : evenTerm l < evenTerm i := by
  induction h with
  | refl => exact evenTerm_lt_succ l
  | step _ ih => exact Nat.lt_trans ih (evenTerm_lt_succ _)

theorem evenTerm_ge {j : Nat} (h : 5 ≤ j) : 93 ≤ evenTerm j := by
  unfold evenTerm
  have h1 := fib_mono (show 7 ≤ j + 2 by omega)
  have h2 : 10 * 8 ≤ 2 * j * fib (j + 1) :=
    Nat.mul_le_mul (by omega) (Nat.le_trans (by decide) (fib_mono (show 6 ≤ j + 1 by omega)))
  have : fib 7 = 13 := by decide
  omega

theorem total_step {j : Nat} (hj : 4 ≤ j) (h : total form (2 * j + 1) = (2 * j + 1) * fib (j + 3)) :
    total form (2 * j + 2) = (2 * j + 2) * fib (j + 4) ∧
      total form (2 * j + 3) = (2 * j + 3) * fib (j + 4) := by
  have e : fib (j + 4) = fib (j + 2) + fib (j + 3) := fib_add_two (j + 2)
  have h2 : total form (2 * j + 2) = (2 * j + 2) * fib (j + 4) := by
    have := total_succ form (2 * j + 1)
    rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega, form_even (by omega), h] at this
    rw [this, e]
    unfold evenTerm
    rw [show j + 1 + 2 = j + 3 by omega, show j + 1 + 1 = j + 2 by omega]
    grind
  refine ⟨h2, ?_⟩
  have := total_succ form (2 * j + 2)
  rw [show 2 * j + 2 + 1 = 2 * (j + 1) + 1 by omega, form_odd (by omega), h2] at this
  rw [show 2 * j + 3 = 2 * (j + 1) + 1 by omega, this, show j + 1 + 3 = j + 4 by omega]
  grind

theorem total_odd (j : Nat) (hj : 4 ≤ j) : total form (2 * j + 1) = (2 * j + 1) * fib (j + 3) := by
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 4 := ⟨j - 4, by omega⟩
  clear hj
  induction d with
  | zero => decide
  | succ d ih =>
    have := (total_step (j := d + 4) (by omega) ih).2
    rw [show 2 * (d + 1 + 4) + 1 = 2 * (d + 4) + 3 by omega, show d + 1 + 4 + 3 = d + 4 + 4 by omega]
    exact this

theorem total_even {j : Nat} (hj : 5 ≤ j) : total form (2 * j) = 2 * j * fib (j + 3) := by
  have := (total_step (j := j - 1) (by omega) (total_odd (j - 1) (by omega))).1
  rw [show 2 * (j - 1) + 2 = 2 * j by omega, show j - 1 + 4 = j + 3 by omega] at this
  exact this

theorem odd_fit {j : Nat} (h : 5 ≤ j) : Fits IsFib form (2 * j + 1) (form (2 * j + 1)) := by
  refine ⟨fib (j + 3), ⟨j + 3, rfl⟩, ?_⟩
  rw [form_odd h, Nat.add_sub_cancel, total_even h, Nat.add_mul, Nat.one_mul]

theorem odd_below {j x : Nat} (h : 5 ≤ j) (hx : x < form (2 * j + 1)) :
    ¬ Fits IsFib form (2 * j + 1) x := by
  rw [form_odd h] at hx
  rintro ⟨v, ⟨m, rfl⟩, he⟩
  rw [Nat.add_sub_cancel, total_even h] at he
  have hup : fib m < fib (j + 3) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 * j + 1)
    simp only [Nat.add_mul, Nat.one_mul] at he ⊢
    omega
  have hlow : fib (j + 2) < fib m := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 * j + 1)
    have hs : fib (j + 2) < 2 * j * fib (j + 1) := fib_succ_lt (i := j + 1) (k := 2 * j) (by omega) (by omega)
    have e : fib (j + 3) = fib (j + 1) + fib (j + 2) := fib_add_two (j + 1)
    rw [e] at he
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul] at he ⊢
    omega
  have := fib_gap (n := j + 1) hlow
  rw [show j + 1 + 2 = j + 3 by omega] at this
  omega

theorem odd_free {j : Nat} (h : 5 ≤ j) : ¬ Used form (2 * j + 1) (form (2 * j + 1)) := by
  rw [form_odd h]
  rintro ⟨k, hk, h1, he⟩
  by_cases hk10 : k < 10
  · have h8 : fib 8 ≤ fib (j + 3) := fib_mono (by omega)
    have : fib 8 = 21 := by decide
    rcases form_small k hk10 with hs | hs | hs
    · omega
    · exact not_fib_between (n := 7) (v := 26) (by decide) (by decide) ⟨j + 3, by omega⟩
    · exact not_fib_between (n := 8) (v := 53) (by decide) (by decide) ⟨j + 3, by omega⟩
  · rcases form_cases k (by omega) with ⟨l, hl, rfl, hf⟩ | ⟨l, hl, rfl, hf⟩
    · have := fib_strict (m := l + 3) (n := j + 3) (by omega) (by omega)
      omega
    · exact evenTerm_not_fib (l := l + 1) (by omega) ⟨j + 3, by rw [← hf, he]⟩

theorem even_fit {i : Nat} (h : 4 ≤ i) : Fits IsFib form (2 * i + 2) (form (2 * i + 2)) := by
  refine ⟨fib (i + 4), ⟨i + 4, rfl⟩, ?_⟩
  rw [form_even h, show 2 * i + 2 - 1 = 2 * i + 1 by omega, total_odd i h]
  have e : fib (i + 4) = fib (i + 2) + fib (i + 3) := fib_add_two (i + 2)
  unfold evenTerm
  rw [e, show i + 1 + 2 = i + 3 by omega, show i + 1 + 1 = i + 2 by omega]
  grind

theorem even_below {i x : Nat} (h : 4 ≤ i) (hx : x < form (2 * i + 2))
    (hu : ¬ Used form (2 * i + 2) x) : ¬ Fits IsFib form (2 * i + 2) x := by
  rw [form_even h] at hx
  unfold evenTerm at hx
  rw [show i + 1 + 2 = i + 3 by omega, show i + 1 + 1 = i + 2 by omega] at hx
  rintro ⟨v, ⟨m, rfl⟩, he⟩
  rw [show 2 * i + 2 - 1 = 2 * i + 1 by omega, total_odd i h] at he
  have e : fib (i + 4) = fib (i + 2) + fib (i + 3) := fib_add_two (i + 2)
  have hup : fib m < fib (i + 4) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 * i + 2)
    rw [e]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul] at he hx ⊢
    omega
  have hlow : fib (i + 2) < fib m := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 * i + 2)
    have hs : fib (i + 2) < (2 * i + 1) * fib (i + 1) :=
      fib_succ_lt (i := i + 1) (k := 2 * i + 1) (by omega) (by omega)
    have e3 : fib (i + 3) = fib (i + 1) + fib (i + 2) := fib_add_two (i + 1)
    rw [e3] at he
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul] at he hs ⊢
    omega
  have hge := fib_gap (n := i + 1) hlow
  rw [show i + 1 + 2 = i + 3 by omega] at hge
  have heq : fib m = fib (i + 3) := by
    by_cases hgt : fib (i + 3) < fib m
    · have := fib_gap (n := i + 2) hgt
      rw [show i + 2 + 2 = i + 4 by omega] at this
      omega
    · omega
  rw [heq] at he
  have hx3 : x = fib (i + 3) := by
    simp only [Nat.add_mul, Nat.one_mul] at he
    omega
  apply hu
  by_cases h4 : i = 4
  · subst h4; exact ⟨5, by omega, by omega, by rw [hx3]; decide⟩
  · exact ⟨2 * i + 1, by omega, by omega, by rw [form_odd (by omega), hx3]⟩

theorem even_free {i : Nat} (h : 4 ≤ i) : ¬ Used form (2 * i + 2) (form (2 * i + 2)) := by
  rw [form_even h]
  rintro ⟨k, hk, h1, he⟩
  by_cases hk10 : k < 10
  · have := evenTerm_ge (j := i + 1) (by omega)
    rcases form_small k hk10 with hs | hs | hs <;> omega
  · rcases form_cases k (by omega) with ⟨l, hl, rfl, hf⟩ | ⟨l, hl, rfl, hf⟩
    · exact evenTerm_not_fib (l := i + 1) (by omega) ⟨l + 3, by rw [← hf, he]⟩
    · have := evenTerm_strict (l := l + 1) (i := i + 1) (by omega)
      omega

theorem step_pos {k : Nat} (hk : 1 ≤ k) : 1 ≤ form k := by
  by_cases h10 : k < 10
  · exact base_pos k h10 hk
  obtain ⟨i, rfl | rfl⟩ : ∃ i, k = 2 * i + 1 ∨ k = 2 * i + 2 := ⟨(k - 1) / 2, by omega⟩
  · rw [form_odd (by omega)]; exact fib_pos _ (by omega)
  · have := evenTerm_ge (j := i + 1) (by omega); rw [form_even (by omega)]; omega

theorem step_free {k : Nat} (hk : 1 ≤ k) : ¬ Used form k (form k) := by
  by_cases h10 : k < 10
  · exact base_free k h10 hk
  obtain ⟨i, rfl | rfl⟩ : ∃ i, k = 2 * i + 1 ∨ k = 2 * i + 2 := ⟨(k - 1) / 2, by omega⟩
  · exact odd_free (by omega)
  · exact even_free (by omega)

theorem step_fit {k : Nat} (hk : 1 ≤ k) : Fits IsFib form k (form k) := by
  by_cases h10 : k < 10
  · obtain ⟨v, hv⟩ := base_fit k h10 hk
    exact (fits_iff hk).2 ⟨v, hv⟩
  obtain ⟨i, rfl | rfl⟩ : ∃ i, k = 2 * i + 1 ∨ k = 2 * i + 2 := ⟨(k - 1) / 2, by omega⟩
  · exact odd_fit (by omega)
  · exact even_fit (by omega)

theorem step_below {k x : Nat} (hk : 1 ≤ k) (hx : x < form k) (h1 : 1 ≤ x) (hu : ¬ Used form k x) :
    ¬ Fits IsFib form k x := by
  by_cases h10 : k < 10
  · rw [fits_iff hk]; exact base_below k h10 x hx h1 hu
  obtain ⟨i, rfl | rfl⟩ : ∃ i, k = 2 * i + 1 ∨ k = 2 * i + 2 := ⟨(k - 1) / 2, by omega⟩
  · exact odd_below (by omega) hx
  · exact even_below (by omega) hx hu

/-- Every sequence that meets the definition of A248982 is `form`. -/
theorem terms (a : Nat → Nat) (g : IsGreedy IsFib 1 a) : ∀ k, 1 ≤ k → a k = form k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    have hb : ∀ j, 1 ≤ j → j < k → a j = form j := fun j h1 h2 => ih j h2 h1
    apply pin g hk (step_pos hk)
    · rw [used_congr hb]; exact step_free hk
    · rw [fits_congr hb]; exact step_fit hk
    · intro x hx h1 hu
      rw [used_congr hb] at hu
      rw [fits_congr hb]
      exact step_below hk hx h1 hu

/-- The definition is met: `form` is a greedy sequence. -/
theorem form_isGreedy : IsGreedy IsFib 1 form := by
  intro n hn
  refine ⟨step_pos hn, step_free hn, step_fit hn, fun x h1 hx => ?_⟩
  by_cases hu : Used form n x
  · exact Or.inl hu
  · exact Or.inr (step_below hn hx h1 hu)

/-- The entry's second conjecture: for `n > 4`, `a(2n + 1) = F(n + 3)`. -/
theorem odd_formula (a : Nat → Nat) (g : IsGreedy IsFib 1 a) (n : Nat) (h : 4 < n) :
    a (2 * n + 1) = fib (n + 3) := by
  rw [terms a g _ (by omega), form_odd (by omega)]

/-- The even terms, Fried's refined formula: for `n ≥ 5`, `a(2n) = F(n + 2) + 2n F(n + 1)`. -/
theorem even_formula (a : Nat → Nat) (g : IsGreedy IsFib 1 a) (n : Nat) (h : 5 ≤ n) :
    a (2 * n) = fib (n + 2) + 2 * n * fib (n + 1) := by
  have e := form_even (i := n - 1) (by omega)
  rw [show 2 * (n - 1) + 2 = 2 * n by omega, show n - 1 + 1 = n by omega] at e
  rw [terms a g _ (by omega), e]
  rfl

theorem evenTerm_rec4 (l : Nat) :
    evenTerm (l + 4) + 2 * evenTerm (l + 1) + evenTerm l = 2 * evenTerm (l + 3) + evenTerm (l + 2) := by
  unfold evenTerm
  have h2 : fib (l + 2) = fib l + fib (l + 1) := fib_add_two l
  have h3 : fib (l + 3) = fib (l + 1) + fib (l + 2) := fib_add_two (l + 1)
  have h4 : fib (l + 4) = fib (l + 2) + fib (l + 3) := fib_add_two (l + 2)
  have h5 : fib (l + 5) = fib (l + 3) + fib (l + 4) := fib_add_two (l + 3)
  have h6 : fib (l + 6) = fib (l + 4) + fib (l + 5) := fib_add_two (l + 4)
  rw [show l + 4 + 2 = l + 6 by omega, show l + 4 + 1 = l + 5 by omega, show l + 1 + 2 = l + 3 by omega,
    show l + 1 + 1 = l + 2 by omega, show l + 3 + 2 = l + 5 by omega, show l + 3 + 1 = l + 4 by omega,
    show l + 2 + 2 = l + 4 by omega, show l + 2 + 1 = l + 3 by omega, h6, h5, h4, h3, h2]
  grind

theorem form_rec4 (n : Nat) (h : 17 < n) :
    form n + 2 * form (n - 6) + form (n - 8) = 2 * form (n - 2) + form (n - 4) := by
  obtain ⟨l, rfl | rfl⟩ : ∃ l, n = 2 * l + 19 ∨ n = 2 * l + 18 := ⟨(n - 18) / 2, by omega⟩
  · rw [show 2 * l + 19 = 2 * (l + 9) + 1 by omega, show 2 * (l + 9) + 1 - 6 = 2 * (l + 6) + 1 by omega,
      show 2 * (l + 9) + 1 - 8 = 2 * (l + 5) + 1 by omega, show 2 * (l + 9) + 1 - 2 = 2 * (l + 8) + 1 by omega,
      show 2 * (l + 9) + 1 - 4 = 2 * (l + 7) + 1 by omega]
    rw [form_odd (by omega), form_odd (by omega), form_odd (by omega), form_odd (by omega),
      form_odd (by omega)]
    have := fib_rec4 (l + 8)
    rw [show l + 8 + 4 = l + 9 + 3 by omega, show l + 8 + 1 = l + 6 + 3 by omega,
      show l + 8 + 3 = l + 8 + 3 by omega, show l + 8 + 2 = l + 7 + 3 by omega,
      show l + 8 = l + 5 + 3 by omega] at this
    omega
  · rw [show 2 * l + 18 = 2 * (l + 8) + 2 by omega, show 2 * (l + 8) + 2 - 6 = 2 * (l + 5) + 2 by omega,
      show 2 * (l + 8) + 2 - 8 = 2 * (l + 4) + 2 by omega, show 2 * (l + 8) + 2 - 2 = 2 * (l + 7) + 2 by omega,
      show 2 * (l + 8) + 2 - 4 = 2 * (l + 6) + 2 by omega]
    rw [form_even (by omega), form_even (by omega), form_even (by omega), form_even (by omega),
      form_even (by omega)]
    have := evenTerm_rec4 (l + 5)
    rw [show l + 5 + 4 = l + 8 + 1 by omega, show l + 5 + 1 = l + 5 + 1 by omega,
      show l + 5 + 3 = l + 7 + 1 by omega, show l + 5 + 2 = l + 6 + 1 by omega,
      show l + 5 = l + 4 + 1 by omega] at this
    omega

/-- The entry's first conjecture (Colin Barker, 2014): `a(n) = 2a(n-2) + a(n-4) - 2a(n-6) - a(n-8)`
for `n > 17`, written without subtraction. -/
theorem conjecture (a : Nat → Nat) (g : IsGreedy IsFib 1 a) (n : Nat) (h : 17 < n) :
    a n + 2 * a (n - 6) + a (n - 8) = 2 * a (n - 2) + a (n - 4) := by
  have t := terms a g
  rw [t n (by omega), t (n - 6) (by omega), t (n - 8) (by omega), t (n - 2) (by omega), t (n - 4) (by omega)]
  exact form_rec4 n h

/-- Both conjectures in A248982, with Fried's Conjecture 2 that they rest on. -/
theorem conjectures :
    (∀ a : Nat → Nat, IsGreedy IsFib 1 a → ∀ n, 17 < n →
      a n + 2 * a (n - 6) + a (n - 8) = 2 * a (n - 2) + a (n - 4)) ∧
    (∀ a : Nat → Nat, IsGreedy IsFib 1 a → ∀ n, 4 < n → a (2 * n + 1) = fib (n + 3)) ∧
    (∀ n, 1 ≤ n → ¬ IsFib (fib (n + 2) + 2 * n * fib (n + 1))) :=
  ⟨conjecture, odd_formula, fried_conjecture⟩

end A248982

/-! ### A245621: the averages are cubes -/

/-- `v` is a perfect cube. -/
def IsCube (v : Nat) : Prop := ∃ m, m ^ 3 = v

namespace A245621

/-- The even terms: `a(2j + 2) = 7j^3 + 12j^2 + 8j + 2`, which is the entry's `7n^3 - 9n^2 + 5n - 1`
at `n = j + 1`. -/
def evenTerm (j : Nat) : Nat := 7 * j ^ 3 + 12 * j ^ 2 + 8 * j + 2

/-- The entry's polynomial, without subtraction. -/
theorem evenTerm_eq_entry (n : Nat) (h : 1 ≤ n) : evenTerm (n - 1) + 9 * n ^ 2 + 1 = 7 * n ^ 3 + 5 * n := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [show j + 1 - 1 = j by omega]
  unfold evenTerm
  grind

/-- The conjectured terms: cubes at the odd places, `evenTerm` at the even ones. -/
def form (k : Nat) : Nat := if k % 2 = 1 then (k / 2) ^ 3 else evenTerm (k / 2 - 1)

theorem form_odd (j : Nat) : form (2 * j + 1) = j ^ 3 := by
  unfold form; rw [ite_eq_left (by omega)]; congr 1; omega

theorem form_even (j : Nat) : form (2 * j + 2) = evenTerm j := by
  unfold form; rw [ite_eq_right (by omega)]; congr 1; omega

theorem evenTerm_succ (j : Nat) : evenTerm (j + 1) = evenTerm j + (21 * j ^ 2 + 45 * j + 27) := by
  unfold evenTerm; grind

theorem evenTerm_strict {l j : Nat} (h : l < j) : evenTerm l < evenTerm j := by
  induction h with
  | refl => rw [evenTerm_succ]; omega
  | step _ ih => rename_i m _; rw [evenTerm_succ m]; omega

theorem cube_lt {m n : Nat} (h : m ^ 3 < n ^ 3) : m < n := by
  by_cases hmn : m < n
  · exact hmn
  · have := Nat.pow_le_pow_left (show n ≤ m by omega) 3; omega

theorem cube_strict {m n : Nat} (h : m < n) : m ^ 3 < n ^ 3 := Nat.pow_lt_pow_left h (by decide)

/-- The two steps' arithmetic: the average goes from `j^3` to `(j + 1)^3` across the even step. -/
theorem even_gap (j : Nat) : (2 * j + 2) * (j + 1) ^ 3 = (2 * j + 1) * j ^ 3 + evenTerm j := by
  unfold evenTerm; grind

theorem total_form (j : Nat) :
    total form (2 * j + 1) = (2 * j + 1) * j ^ 3 ∧ total form (2 * j + 2) = (2 * j + 2) * (j + 1) ^ 3 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have h3 : total form (2 * (j + 1) + 1) = (2 * (j + 1) + 1) * (j + 1) ^ 3 := by
      rw [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega, total_succ, ih.2,
        show 2 * j + 2 + 1 = 2 * (j + 1) + 1 by omega, form_odd]
      grind
    refine ⟨h3, ?_⟩
    rw [show 2 * (j + 1) + 2 = (2 * (j + 1) + 1) + 1 by omega, total_succ, h3,
      show 2 * (j + 1) + 1 + 1 = 2 * (j + 1) + 2 by omega, form_even, ← even_gap (j + 1)]

theorem total_even (j : Nat) : total form (2 * j) = 2 * j * j ^ 3 := by
  cases j with
  | zero => rfl
  | succ i => rw [show 2 * (i + 1) = 2 * i + 2 by omega, (total_form i).2]

/-! The steps. Odd: the cube `j^3` is the least that fits. Even: the least that fits is
`evenTerm j`, once `j^3`, which the odd step before it used, is ruled out. -/

theorem odd_fit (j : Nat) : Fits IsCube form (2 * j + 1) (form (2 * j + 1)) := by
  refine ⟨j ^ 3, ⟨j, rfl⟩, ?_⟩
  rw [form_odd, Nat.add_sub_cancel, total_even, Nat.add_mul, Nat.one_mul]

theorem odd_below {j x : Nat} (hx : x < form (2 * j + 1)) : ¬ Fits IsCube form (2 * j + 1) x := by
  rw [form_odd] at hx
  rintro ⟨v, ⟨m, rfl⟩, he⟩
  rw [Nat.add_sub_cancel, total_even] at he
  have hm : m < j := by
    apply cube_lt
    apply Nat.lt_of_mul_lt_mul_left (a := 2 * j + 1)
    simp only [Nat.add_mul, Nat.one_mul] at he ⊢
    omega
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hc : (2 * i + 3) * m ^ 3 ≤ (2 * i + 3) * i ^ 3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
  have key : (2 * (i + 1)) * (i + 1) ^ 3 = (2 * i + 3) * i ^ 3 + (5 * i ^ 3 + 12 * i ^ 2 + 8 * i + 2) := by
    grind
  rw [show 2 * (i + 1) + 1 = 2 * i + 3 by omega] at he
  omega

theorem odd_free (hE : ∀ j, ¬ IsCube (evenTerm j)) (j : Nat) :
    ¬ Used form (2 * j + 1) (form (2 * j + 1)) := by
  rw [form_odd]
  rintro ⟨k, hk, h1, he⟩
  obtain ⟨l, rfl | rfl⟩ : ∃ l, k = 2 * l + 1 ∨ k = 2 * l + 2 := ⟨(k - 1) / 2, by omega⟩
  · rw [form_odd] at he
    have := cube_strict (show l < j by omega)
    omega
  · rw [form_even] at he
    exact hE l ⟨j, he.symm⟩

theorem even_fit (j : Nat) : Fits IsCube form (2 * j + 2) (form (2 * j + 2)) := by
  refine ⟨(j + 1) ^ 3, ⟨j + 1, rfl⟩, ?_⟩
  rw [form_even, show 2 * j + 2 - 1 = 2 * j + 1 by omega, (total_form j).1, even_gap]

theorem even_below {j x : Nat} (hx : x < form (2 * j + 2)) (hu : ¬ Used form (2 * j + 2) x) :
    ¬ Fits IsCube form (2 * j + 2) x := by
  rw [form_even] at hx
  rintro ⟨v, ⟨m, rfl⟩, he⟩
  rw [show 2 * j + 2 - 1 = 2 * j + 1 by omega, (total_form j).1] at he
  have hg := even_gap j
  have hm : m < j + 1 := by
    apply cube_lt
    apply Nat.lt_of_mul_lt_mul_left (a := 2 * j + 2)
    omega
  have hmj : m = j := by
    by_cases hlt : m < j
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hc : (2 * (i + 1) + 2) * m ^ 3 ≤ (2 * (i + 1) + 2) * i ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
      have key : (2 * (i + 1) + 1) * (i + 1) ^ 3 =
          (2 * (i + 1) + 2) * i ^ 3 + (5 * i ^ 3 + 15 * i ^ 2 + 11 * i + 3) := by grind
      omega
    · omega
  subst hmj
  have hx3 : x = m ^ 3 := by
    simp only [Nat.add_mul, Nat.one_mul] at he
    omega
  exact hu ⟨2 * m + 1, by omega, by omega, by rw [form_odd, hx3]⟩

theorem even_free (hE : ∀ j, ¬ IsCube (evenTerm j)) (j : Nat) :
    ¬ Used form (2 * j + 2) (form (2 * j + 2)) := by
  rw [form_even]
  rintro ⟨k, hk, h1, he⟩
  obtain ⟨l, rfl | rfl⟩ : ∃ l, k = 2 * l + 1 ∨ k = 2 * l + 2 := ⟨(k - 1) / 2, by omega⟩
  · rw [form_odd] at he
    exact hE j ⟨l, he⟩
  · rw [form_even] at he
    have := evenTerm_strict (show l < j by omega)
    omega

theorem step_free (hE : ∀ j, ¬ IsCube (evenTerm j)) {k : Nat} (hk : 1 ≤ k) : ¬ Used form k (form k) := by
  obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2 * j + 1 ∨ k = 2 * j + 2 := ⟨(k - 1) / 2, by omega⟩
  · exact odd_free hE j
  · exact even_free hE j

theorem step_fit {k : Nat} (hk : 1 ≤ k) : Fits IsCube form k (form k) := by
  obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2 * j + 1 ∨ k = 2 * j + 2 := ⟨(k - 1) / 2, by omega⟩
  · exact odd_fit j
  · exact even_fit j

theorem step_below {k x : Nat} (hk : 1 ≤ k) (hx : x < form k) (hu : ¬ Used form k x) :
    ¬ Fits IsCube form k x := by
  obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2 * j + 1 ∨ k = 2 * j + 2 := ⟨(k - 1) / 2, by omega⟩
  · exact odd_below hx
  · exact even_below hx hu

/-- If no `evenTerm j` is a cube, every sequence that meets the definition of A245621 is `form`. -/
theorem terms_of (hE : ∀ j, ¬ IsCube (evenTerm j)) (a : Nat → Nat) (g : IsGreedy IsCube 0 a) :
    ∀ k, 1 ≤ k → a k = form k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    have hb : ∀ j, 1 ≤ j → j < k → a j = form j := fun j h1 h2 => ih j h2 h1
    apply pin g hk (Nat.zero_le _)
    · rw [used_congr hb]; exact step_free hE hk
    · rw [fits_congr hb]; exact step_fit hk
    · intro x hx _ hu
      rw [used_congr hb] at hu
      rw [fits_congr hb]
      exact step_below hk hx hu

/-- The conjecture in A245621 (Derek Orr, 2014) holds exactly when `7n^3 - 9n^2 + 5n - 1` is never a
cube for `n ≥ 1`: written with `n = j + 1`, never `evenTerm j`. If it were `m^3`, the greedy
sequence could not use `m^3` twice, at place `2m + 1` and at place `2j + 2`. -/
theorem conjecture_iff (a : Nat → Nat) (g : IsGreedy IsCube 0 a) :
    (∀ j, a (2 * j + 1) = j ^ 3 ∧ a (2 * j + 2) = evenTerm j) ↔ ∀ j, ¬ IsCube (evenTerm j) := by
  constructor
  · rintro hf j ⟨m, hm⟩
    have h1 := (hf m).1
    have h2 := (hf j).2
    rcases Nat.lt_or_gt_of_ne (show 2 * j + 2 ≠ 2 * m + 1 by omega) with hlt | hlt
    · exact (g (2 * m + 1) (by omega)).2.1 ⟨2 * j + 2, hlt, by omega, by rw [h2, h1, hm]⟩
    · exact (g (2 * j + 2) (by omega)).2.1 ⟨2 * m + 1, hlt, by omega, by rw [h1, h2, hm]⟩
  · intro hE j
    have t := terms_of hE a g
    exact ⟨by rw [t _ (by omega), form_odd], by rw [t _ (by omega), form_even]⟩

theorem isCube_unbounded (N : Nat) : ∃ v, N ≤ v ∧ IsCube v := by
  refine ⟨N ^ 3, ?_, N, rfl⟩
  rcases Nat.eq_zero_or_pos N with rfl | h
  · exact Nat.zero_le _
  · have := Nat.pow_le_pow_right h (show 1 ≤ 3 by decide)
    rwa [Nat.pow_one] at this

/-- The reduction, with a greedy sequence to apply it to. -/
theorem reduction :
    (∃ a, IsGreedy IsCube 0 a) ∧ ∀ a : Nat → Nat, IsGreedy IsCube 0 a →
      ((∀ j, a (2 * j + 1) = j ^ 3 ∧ a (2 * j + 2) = evenTerm j) ↔ ∀ j, ¬ IsCube (evenTerm j)) :=
  ⟨exists_greedy isCube_unbounded 0, conjecture_iff⟩

end A245621

/-! ### Averages that are triangular numbers -/

/-- The triangular numbers: 0, 1, 3, 6, 10, ... -/
def tri (m : Nat) : Nat := m * (m + 1) / 2

theorem two_tri (m : Nat) : 2 * tri m = m * (m + 1) := by
  unfold tri
  obtain ⟨q, rfl | rfl⟩ : ∃ q, m = 2 * q ∨ m = 2 * q + 1 := ⟨m / 2, by omega⟩
  · rw [show 2 * q * (2 * q + 1) = 2 * (q * (2 * q + 1)) by grind, Nat.mul_div_cancel_left _ (by decide)]
  · rw [show (2 * q + 1) * (2 * q + 1 + 1) = 2 * ((2 * q + 1) * (q + 1)) by grind,
      Nat.mul_div_cancel_left _ (by decide)]

theorem tri_succ (m : Nat) : tri (m + 1) = tri m + (m + 1) := by
  have h1 := two_tri m
  have h2 := two_tri (m + 1)
  have : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by grind
  omega

theorem le_tri : ∀ m, m ≤ tri m
  | 0 => Nat.le_refl _
  | m + 1 => by have := le_tri m; rw [tri_succ]; omega

theorem tri_mono {m n : Nat} (h : m ≤ n) : tri m ≤ tri n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rename_i k _; rw [tri_succ k]; omega

theorem tri_strict {m n : Nat} (h : m < n) : tri m < tri n := by
  have := tri_mono (show m + 1 ≤ n by omega)
  rw [tri_succ] at this
  omega

theorem lt_of_tri_lt {m n : Nat} (h : tri m < tri n) : m < n := by
  by_cases hmn : m < n
  · exact hmn
  · have := tri_mono (show n ≤ m by omega); omega

/-- `v` is a triangular number. -/
def IsTri (v : Nat) : Prop := ∃ m, tri m = v

instance : DecidablePred IsTri := fun v =>
  decidable_of_iff (∃ m, m < v + 1 ∧ tri m = v)
    ⟨fun ⟨m, _, h⟩ => ⟨m, h⟩, fun ⟨m, h⟩ => ⟨m, by have := le_tri m; omega, h⟩⟩

theorem isTri_unbounded (N : Nat) : ∃ v, N ≤ v ∧ IsTri v := ⟨tri N, le_tri N, N, rfl⟩

namespace A249264

/-- The odd terms past the start: `a(2j + 1) = lift j`, which lifts the average from `tri j` to
`tri (j + 1)`. It is the entry's heptagonal number `n(5n - 3)/2` at `n = j + 1`. -/
def lift (j : Nat) : Nat := tri (j + 1) + 2 * j * (j + 1)

theorem lift_eq (n : Nat) (h : 1 ≤ n) : lift (n - 1) = n * (5 * n - 3) / 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [show j + 1 - 1 = j by omega, show 5 * (j + 1) - 3 = 5 * j + 2 by omega]
  have h2 := two_tri (j + 1)
  have : (j + 1) * (5 * j + 2) = 2 * lift j := by unfold lift; grind
  rw [this, Nat.mul_div_cancel_left _ (by decide)]

theorem lift_succ (j : Nat) : lift (j + 1) = lift j + (5 * j + 6) := by
  unfold lift
  rw [tri_succ (j + 1)]
  grind

theorem lift_strict {l j : Nat} (h : l < j) : lift l < lift j := by
  induction h with
  | refl => rw [lift_succ]; omega
  | step _ ih => rename_i m _; rw [lift_succ m]; omega

theorem lift_mono {l j : Nat} (h : l ≤ j) : lift l ≤ lift j := by
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · exact Nat.le_of_lt (lift_strict h)
  · exact Nat.le_refl _

/-- The two steps' arithmetic: lifting the average from `tri j` to `tri (j + 1)` takes `lift j`. -/
theorem lift_step (j : Nat) : 2 * j * tri j + lift j = (2 * j + 1) * tri (j + 1) := by
  unfold lift
  rw [tri_succ]
  grind

/-- The terms as `terms` proves them to be up to place 985: twelve to start, then `lift` at the
odd places and the triangular numbers at the even ones. Past 985 it is only the conjectured
pattern: `form 986 = tri 493`, but `term_986` shows the sequence takes 608855 there. -/
def form (k : Nat) : Nat :=
  if k ≤ 12 then [0, 0, 2, 1, 9, 3, 21, 6, 38, 10, 60, 15, 87].getD k 0
  else if k % 2 = 1 then lift (k / 2) else tri (k / 2)

theorem form_odd {j : Nat} (h : 6 ≤ j) : form (2 * j + 1) = lift j := by
  unfold form
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1; omega

theorem form_even {j : Nat} (h : 6 ≤ j) : form (2 * j + 2) = tri (j + 1) := by
  unfold form
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1; omega

/-! The first twelve terms, checked one by one: each average is `tri (k / 2)`. -/

theorem base_free : ∀ k, k < 13 → 1 ≤ k → ¬ Used form k (form k) := by decide

theorem base_fit : ∀ k, k < 13 → 1 ≤ k → total form (k - 1) + form k = k * tri (k / 2) := by decide

theorem base_below : ∀ k, k < 13 → 1 ≤ k → ∀ x, x < form k → ¬ Used form k x →
    ∀ m, m < 7 → total form (k - 1) + x ≠ k * tri m := by decide

theorem base_small : ∀ k, k < 13 → form k ≤ 87 := by decide

theorem base_not_tri : ∀ k, k < 13 → ∀ i, i < 14 → 7 ≤ i → form k ≠ tri i := by decide

/-! The totals: after `2j + 2` terms the average is `tri (j + 1)`, and after `2j + 1` too. -/

theorem total_pair (j : Nat) (hj : 5 ≤ j) :
    total form (2 * j + 2) = (2 * j + 2) * tri (j + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 5 := ⟨j - 5, by omega⟩
  clear hj
  induction d with
  | zero => decide
  | succ d ih =>
    have h1 := total_succ form (2 * (d + 5) + 2)
    have h2 := total_succ form (2 * (d + 5) + 2 + 1)
    rw [show 2 * (d + 5) + 2 + 1 = 2 * (d + 6) + 1 by omega, form_odd (by omega), ih] at h1
    rw [show 2 * (d + 5) + 2 + 1 = 2 * (d + 6) + 1 by omega,
      show 2 * (d + 6) + 1 + 1 = 2 * (d + 6) + 2 by omega, form_even (by omega), h1] at h2
    rw [show d + 1 + 5 = d + 6 by omega, h2]
    have := lift_step (d + 6)
    rw [show 2 * (d + 6) = 2 * (d + 5) + 2 by omega, show d + 6 = d + 5 + 1 by omega] at this
    rw [show d + 6 = d + 5 + 1 by omega, this]
    grind

theorem total_even {j : Nat} (h : 6 ≤ j) : total form (2 * j) = 2 * j * tri j := by
  have := total_pair (j - 1) (by omega)
  rw [show 2 * (j - 1) + 2 = 2 * j by omega, show j - 1 + 1 = j by omega] at this
  exact this

theorem total_odd {j : Nat} (h : 6 ≤ j) : total form (2 * j + 1) = (2 * j + 1) * tri (j + 1) := by
  rw [total_succ, total_even h, form_odd h, lift_step]

/-! The steps. Odd: `lift j` is the least that fits, once `tri j`, used at the step before, is
ruled out. Even: `tri (j + 1)` keeps the average, and nothing smaller fits at all. -/

theorem odd_fit {j : Nat} (h : 6 ≤ j) : Fits IsTri form (2 * j + 1) (form (2 * j + 1)) := by
  refine ⟨tri (j + 1), ⟨j + 1, rfl⟩, ?_⟩
  rw [form_odd h, Nat.add_sub_cancel, total_even h, lift_step]

theorem tri_used {j : Nat} (h : 6 ≤ j) : Used form (2 * j + 1) (tri j) := by
  by_cases h6 : j = 6
  · subst h6; exact ⟨6, by omega, by omega, by decide⟩
  · exact ⟨2 * (j - 1) + 2, by omega, by omega, by rw [form_even (by omega)]; congr 1; omega⟩

theorem odd_below {j x : Nat} (h : 6 ≤ j) (hx : x < form (2 * j + 1)) (hu : ¬ Used form (2 * j + 1) x) :
    ¬ Fits IsTri form (2 * j + 1) x := by
  rw [form_odd h] at hx
  rintro ⟨v, ⟨m, rfl⟩, he⟩
  rw [Nat.add_sub_cancel, total_even h] at he
  have hs := lift_step j
  have hm : m < j + 1 := by
    apply lt_of_tri_lt
    apply Nat.lt_of_mul_lt_mul_left (a := 2 * j + 1)
    omega
  have hmj : m = j := by
    by_cases hlt : m < j
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hc : (2 * (i + 1) + 1) * tri m ≤ (2 * (i + 1) + 1) * tri i :=
        Nat.mul_le_mul_left _ (tri_mono (by omega))
      have k1 : 2 * (i + 1) * tri (i + 1) = 2 * (i + 1) * tri i + 2 * ((i + 1) * (i + 1)) := by
        rw [tri_succ]; grind
      have k2 : (2 * (i + 1) + 1) * tri i = 2 * (i + 1) * tri i + tri i := by grind
      have k3 : i * (i + 1) ≤ (i + 1) * (i + 1) := Nat.mul_le_mul_right _ (by omega)
      have k4 : 1 ≤ (i + 1) * (i + 1) := Nat.mul_pos (by omega) (by omega)
      have := two_tri i
      omega
    · omega
  subst hmj
  have k : (2 * m + 1) * tri m = 2 * m * tri m + tri m := by grind
  have hx' : x = tri m := by omega
  exact hu (hx' ▸ tri_used h)

theorem odd_free {j : Nat} (h : 6 ≤ j) : ¬ Used form (2 * j + 1) (form (2 * j + 1)) := by
  rw [form_odd h]
  rintro ⟨k, hk, h1, he⟩
  by_cases hk12 : k < 13
  · have := base_small k hk12
    have := lift_mono h
    have : lift 6 = 112 := by decide
    omega
  obtain ⟨l, rfl | rfl⟩ : ∃ l, k = 2 * l + 1 ∨ k = 2 * l + 2 := ⟨(k - 1) / 2, by omega⟩
  · rw [form_odd (by omega)] at he
    have := lift_strict (show l < j by omega)
    omega
  · rw [form_even (by omega)] at he
    have := tri_mono (show l + 1 ≤ j by omega)
    have := tri_strict (show j < j + 1 by omega)
    unfold lift at he
    omega

theorem even_fit {j : Nat} (h : 6 ≤ j) : Fits IsTri form (2 * j + 2) (form (2 * j + 2)) := by
  refine ⟨tri (j + 1), ⟨j + 1, rfl⟩, ?_⟩
  rw [form_even h, show 2 * j + 2 - 1 = 2 * j + 1 by omega, total_odd h]
  grind

theorem even_below {j x : Nat} (h : 6 ≤ j) (hx : x < form (2 * j + 2)) :
    ¬ Fits IsTri form (2 * j + 2) x := by
  rw [form_even h] at hx
  rintro ⟨v, ⟨m, rfl⟩, he⟩
  rw [show 2 * j + 2 - 1 = 2 * j + 1 by omega, total_odd h] at he
  have k0 : (2 * j + 2) * tri (j + 1) = (2 * j + 1) * tri (j + 1) + tri (j + 1) := by grind
  have hm : m < j + 1 := by
    apply lt_of_tri_lt
    apply Nat.lt_of_mul_lt_mul_left (a := 2 * j + 2)
    omega
  have hc : (2 * j + 2) * tri m ≤ (2 * j + 2) * tri j := Nat.mul_le_mul_left _ (tri_mono (by omega))
  have k1 : (2 * j + 1) * tri (j + 1) = (2 * j + 1) * tri j + (2 * j + 1) * (j + 1) := by
    rw [tri_succ]; grind
  have k2 : (2 * j + 2) * tri j = (2 * j + 1) * tri j + tri j := by grind
  have k3 : j * (j + 1) ≤ (2 * j + 1) * (j + 1) := Nat.mul_le_mul_right _ (by omega)
  have k4 : 1 ≤ (2 * j + 1) * (j + 1) := Nat.mul_pos (by omega) (by omega)
  have := two_tri j
  omega

/-! Where the pattern breaks. `lift j` is triangular exactly when `(10j + 7)^2 - 5(2m + 1)^2 = 4`, a Pell
equation with infinitely many solutions. The first with `j ≥ 6` is `lift 220 = tri 493 = 121771`.
Below it, each `lift j` lies strictly between two neighbouring triangular numbers; the index of the
lower one is found by an integer square root, and the kernel checks the two inequalities. -/

/-- Binary search for an integer square root, with fuel. Only its answers are used, and each is
checked. -/
def sqrtSearch : Nat → Nat → Nat → Nat → Nat
  | 0, _, lo, _ => lo
  | fuel + 1, n, lo, hi =>
    if hi ≤ lo + 1 then lo
    else if ((lo + hi) / 2) * ((lo + hi) / 2) ≤ n then sqrtSearch fuel n ((lo + hi) / 2) hi
    else sqrtSearch fuel n lo ((lo + hi) / 2)

/-- The index of the largest triangular number at most `v`, when the search succeeds. -/
def triIndex (v : Nat) : Nat := (sqrtSearch 64 (8 * v + 1) 0 (8 * v + 2) - 1) / 2

theorem lift_between : ∀ j, j < 220 → 6 ≤ j →
    tri (triIndex (lift j)) < lift j ∧ lift j < tri (triIndex (lift j) + 1) := by
  decide +kernel

theorem lift_not_tri {j : Nat} (h6 : 6 ≤ j) (h : j < 220) (m : Nat) : lift j ≠ tri m := by
  intro he
  obtain ⟨h1, h2⟩ := lift_between j h h6
  rw [he] at h1 h2
  have := lt_of_tri_lt h1
  have := lt_of_tri_lt h2
  omega

theorem lift_220 : lift 220 = tri 493 := by decide

theorem even_free {j : Nat} (h : 6 ≤ j) (hb : j ≤ 491) : ¬ Used form (2 * j + 2) (form (2 * j + 2)) := by
  rw [form_even h]
  rintro ⟨k, hk, h1, he⟩
  by_cases hk12 : k < 13
  · by_cases hj : j + 1 < 14
    · exact base_not_tri k hk12 (j + 1) hj (by omega) he
    · have := base_small k hk12
      have := tri_mono (show 14 ≤ j + 1 by omega)
      have : tri 14 = 105 := by decide
      omega
  obtain ⟨l, rfl | rfl⟩ : ∃ l, k = 2 * l + 1 ∨ k = 2 * l + 2 := ⟨(k - 1) / 2, by omega⟩
  · rw [form_odd (by omega)] at he
    by_cases hl : l < 220
    · exact lift_not_tri (by omega) hl _ he
    · have := lift_mono (show 220 ≤ l by omega)
      have := tri_strict (show j + 1 < 493 by omega)
      rw [lift_220] at *
      omega
  · rw [form_even (by omega)] at he
    have := tri_strict (show l + 1 < j + 1 by omega)
    omega

/-! Every step up to place 985, then the sequence. -/

theorem step_free {k : Nat} (hk : 1 ≤ k) (hK : k ≤ 985) : ¬ Used form k (form k) := by
  by_cases h13 : k < 13
  · exact base_free k h13 hk
  obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2 * j + 1 ∨ k = 2 * j + 2 := ⟨(k - 1) / 2, by omega⟩
  · exact odd_free (by omega)
  · exact even_free (by omega) (by omega)

theorem step_fit {k : Nat} (hk : 1 ≤ k) : Fits IsTri form k (form k) := by
  by_cases h13 : k < 13
  · exact ⟨tri (k / 2), ⟨k / 2, rfl⟩, base_fit k h13 hk⟩
  obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2 * j + 1 ∨ k = 2 * j + 2 := ⟨(k - 1) / 2, by omega⟩
  · exact odd_fit (by omega)
  · exact even_fit (by omega)

theorem step_below {k x : Nat} (hk : 1 ≤ k) (hx : x < form k) (hu : ¬ Used form k x) :
    ¬ Fits IsTri form k x := by
  by_cases h13 : k < 13
  · rintro ⟨v, ⟨m, rfl⟩, he⟩
    have hf := base_fit k h13 hk
    have : m < k / 2 := by
      apply lt_of_tri_lt
      apply Nat.lt_of_mul_lt_mul_left (a := k)
      omega
    exact base_below k h13 hk x hx hu m (by omega) he
  obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2 * j + 1 ∨ k = 2 * j + 2 := ⟨(k - 1) / 2, by omega⟩
  · exact odd_below (by omega) hx hu
  · exact even_below (by omega) hx

/-- Every sequence that meets the definition of A249264 is `form` up to place 985. -/
theorem terms (a : Nat → Nat) (g : IsGreedy IsTri 0 a) : ∀ k, 1 ≤ k → k ≤ 985 → a k = form k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk hK
    have hb : ∀ j, 1 ≤ j → j < k → a j = form j := fun j h1 h2 => ih j h2 h1 (by omega)
    apply pin g hk (Nat.zero_le _)
    · rw [used_congr hb]; exact step_free hk hK
    · rw [fits_congr hb]; exact step_fit hk
    · intro x hx _ hu
      rw [used_congr hb] at hu
      rw [fits_congr hb]
      exact step_below hk hx hu

theorem form_le {k : Nat} (hk : 1 ≤ k) (hK : k ≤ 985) : form k ≤ lift 492 := by
  by_cases h13 : k < 13
  · have := base_small k h13
    have := lift_mono (show 6 ≤ 492 by omega)
    have : lift 6 = 112 := by decide
    omega
  obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2 * j + 1 ∨ k = 2 * j + 2 := ⟨(k - 1) / 2, by omega⟩
  · rw [form_odd (by omega)]; exact lift_mono (by omega)
  · rw [form_even (by omega)]
    have := lift_mono (show j ≤ 492 by omega)
    unfold lift at this ⊢
    omega

/-- Place 986 breaks the pattern: `tri 493`, which would keep the average, is `a(441)` already. -/
theorem term_986 (a : Nat → Nat) (g : IsGreedy IsTri 0 a) : a 986 = 608855 := by
  have hb : ∀ j, 1 ≤ j → j < 986 → a j = form j := fun j h1 h2 => terms a g j h1 (by omega)
  have ht : total form 985 = 985 * tri 493 := total_odd (j := 492) (by omega)
  have t493 : tri 493 = 121771 := by decide
  have t494 : tri 494 = 122265 := by decide
  have t492 : tri 492 = 121278 := by decide
  have l492 : lift 492 = 606883 := by decide
  apply pin g (by omega) (Nat.zero_le _)
  · rw [used_congr hb]
    rintro ⟨k, hk, h1, he⟩
    have := form_le h1 (show k ≤ 985 by omega)
    omega
  · rw [fits_congr hb]
    exact ⟨tri 494, ⟨494, rfl⟩, by rw [show 986 - 1 = 985 from rfl, ht, t493, t494]⟩
  · intro x hx _ hu
    rw [used_congr hb] at hu
    rw [fits_congr hb]
    rintro ⟨v, ⟨m, rfl⟩, he⟩
    rw [show 986 - 1 = 985 from rfl, ht, t493] at he
    have hm : m < 494 := by
      apply lt_of_tri_lt
      apply Nat.lt_of_mul_lt_mul_left (a := 986)
      omega
    by_cases h493 : m = 493
    · subst h493
      rw [t493] at he
      exact hu ⟨441, by omega, by omega, by
        rw [show 441 = 2 * 220 + 1 from rfl, form_odd (by omega), lift_220, t493]; omega⟩
    · have := Nat.mul_le_mul_left 986 (tri_mono (show m ≤ 492 by omega))
      omega

/-- The conjecture in OEIS A249264 (Derek Orr, 2014), that `a(2n - 1) = n(5n - 3)/2` and
`a(2n) = n(n + 1)/2` for every `n > 6`, is false. A greedy sequence exists; in every one the
formulas hold for `6 < n < 493` and at place 985, and then `a(986) = 608855` instead of
`493 · 494 / 2 = 121771`, which is `a(441)`. -/
theorem refuted :
    (∃ a, IsGreedy IsTri 0 a) ∧
    ∀ a : Nat → Nat, IsGreedy IsTri 0 a →
      ¬ (∀ n, 6 < n → a (2 * n - 1) = n * (5 * n - 3) / 2 ∧ a (2 * n) = n * (n + 1) / 2) ∧
      (∀ n, 6 < n → n < 493 → a (2 * n - 1) = n * (5 * n - 3) / 2 ∧ a (2 * n) = n * (n + 1) / 2) ∧
      a 985 = 493 * (5 * 493 - 3) / 2 ∧ a 986 = 608855 := by
  refine ⟨exists_greedy isTri_unbounded 0, fun a g => ?_⟩
  have h986 := term_986 a g
  have hform : ∀ n, 6 < n → n < 494 →
      a (2 * n - 1) = n * (5 * n - 3) / 2 ∧ (n < 493 → a (2 * n) = n * (n + 1) / 2) := by
    intro n h1 h2
    refine ⟨?_, fun h3 => ?_⟩
    · rw [terms a g _ (by omega) (by omega), show 2 * n - 1 = 2 * (n - 1) + 1 by omega,
        form_odd (by omega), lift_eq n (by omega)]
    · rw [terms a g _ (by omega) (by omega), show 2 * n = 2 * (n - 1) + 2 by omega,
        form_even (by omega), show n - 1 + 1 = n by omega]
      rfl
  refine ⟨fun hc => ?_, fun n h1 h2 => ⟨(hform n h1 (by omega)).1, (hform n h1 (by omega)).2 h2⟩,
    (hform 493 (by omega) (by omega)).1, h986⟩
  have := (hc 493 (by omega)).2
  rw [h986] at this
  exact absurd this (by decide)

end A249264

end Semagram.Greedy
