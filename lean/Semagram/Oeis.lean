/-
Conjectures from the OEIS, proved. Each cites its entry; OEIS data is CC BY-SA 4.0.
A173644: the least positive `m` with `n^2 + 7m` a square satisfies `a(n) = 2 a(n - 7) - a(n - 14)`;
and for every modulus `p`, the least `m` with `n^2 + pm` a square satisfies `a(n + 2p) + a(n) = 2 a(n + p)`.
Semagrams: a173644 (fact), least-square-steps (fact).
-/

namespace Semagram.Oeis

/-- `x` is a perfect square. -/
def IsSquare (x : Nat) : Prop := ∃ k, k * k = x

/-- OEIS A173644, as the entry defines it: `m` is the smallest positive integer such that
`n^2 + 7m` is a square. -/
def IsA173644 (n m : Nat) : Prop :=
  0 < m ∧ IsSquare (n * n + 7 * m) ∧ ∀ m', 0 < m' → m' < m → ¬IsSquare (n * n + 7 * m')

/-- The least step `d ≥ 1` from `n` up to a root `n + d` with `7 ∣ d (2n + d)`: `d ≡ -2n ≡ 5n`
(mod 7), or `7` when `7 ∣ n`. It depends only on `n` mod 7. -/
def step (n : Nat) : Nat := if n % 7 = 0 then 7 else 5 * n % 7

/-- The closed form: `(n + step n)^2 = n^2 + 7 * closed n`. -/
def closed (n : Nat) : Nat := step n * (2 * n + step n) / 7

theorem step_pos (n : Nat) : 0 < step n := by
  unfold step; split <;> omega

theorem step_le (n : Nat) : step n ≤ 7 := by
  unfold step; split <;> omega

theorem step_add_seven (n : Nat) : step (n + 7) = step n := by
  unfold step; split <;> split <;> omega

/-- Seven is prime, checked on the 49 pairs of residues: if `7 ∣ x y`, it divides `x` or `y`. -/
theorem seven_prime (x y : Nat) (h : x * y % 7 = 0) : x % 7 = 0 ∨ y % 7 = 0 := by
  have key : ∀ a, a < 7 → ∀ b, b < 7 → a * b % 7 = 0 → a = 0 ∨ b = 0 := by decide
  rw [Nat.mul_mod] at h
  exact key _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)) h

/-- The step makes `d (2n + d)` a multiple of seven. -/
theorem seven_dvd (n : Nat) : step n * (2 * n + step n) % 7 = 0 := by
  rw [Nat.mul_mod]
  unfold step
  split
  · simp
  · have h : (2 * n + 5 * n % 7) % 7 = 0 := by omega
    rw [h, Nat.mul_zero]

theorem seven_mul_closed (n : Nat) : 7 * closed n = step n * (2 * n + step n) :=
  Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (seven_dvd n))

theorem closed_pos (n : Nat) : 0 < closed n := by
  have h := seven_mul_closed n
  have hp : 0 < step n * (2 * n + step n) := Nat.mul_pos (step_pos n) (by have := step_pos n; omega)
  omega

/-- `n^2 + 7 * closed n` is the square of `n + step n`. -/
theorem closed_square (n : Nat) : IsSquare (n * n + 7 * closed n) :=
  ⟨n + step n, by rw [seven_mul_closed]; grind⟩

/-- Nothing smaller works: a square `(n + d)^2 = n^2 + 7m` needs `7 ∣ d (2n + d)`, so `d` is at
least the step, and `m` at least the closed form. -/
theorem closed_least (n m : Nat) (hm : 0 < m) (hsq : IsSquare (n * n + 7 * m)) : closed n ≤ m := by
  obtain ⟨k, hk⟩ := hsq
  have hkn : n < k := by
    apply Nat.lt_of_not_le
    intro hle
    have : k * k ≤ n * n := Nat.mul_le_mul hle hle
    omega
  obtain ⟨d, rfl⟩ : ∃ d, k = n + d := ⟨k - n, by omega⟩
  have hsplit : (n + d) * (n + d) = n * n + d * (2 * n + d) := by grind
  have h7 : d * (2 * n + d) = 7 * m := by omega
  have hstep : step n ≤ d := by
    rcases seven_prime d (2 * n + d) (by omega) with h | h
    · have := step_le n; omega
    · unfold step; split <;> omega
  have hmono : step n * (2 * n + step n) ≤ d * (2 * n + d) := Nat.mul_le_mul hstep (by omega)
  have := seven_mul_closed n
  omega

/-- The closed form is A173644: it meets the entry's definition. -/
theorem closed_spec (n : Nat) : IsA173644 n (closed n) :=
  ⟨closed_pos n, closed_square n, fun m' hm' hlt hsq =>
    Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt (closed_least n m' hm' hsq))⟩

/-- And it is the only value that does: the least is unique. -/
theorem eq_closed (n m : Nat) (h : IsA173644 n m) : m = closed n := by
  obtain ⟨hm, hsq, hleast⟩ := h
  have h1 := closed_least n m hm hsq
  have h2 : ¬closed n < m := fun hlt => hleast _ (closed_pos n) hlt (closed_square n)
  omega

/-- Seven further on, the step is the same and the closed form grows by twice the step. -/
theorem closed_add_seven (n : Nat) : closed (n + 7) = closed n + 2 * step n := by
  unfold closed
  rw [step_add_seven]
  have h : step n * (2 * (n + 7) + step n) = step n * (2 * n + step n) + 7 * (2 * step n) := by grind
  rw [h, Nat.add_mul_div_left _ _ (by decide)]

/-- OEIS A173644, the entry's conjecture: `a(n) = 2 a(n - 7) - a(n - 14)`, written without
subtraction for every `n ≥ 1`, where the sequence starts. -/
theorem a173644_conjecture (a : Nat → Nat) (ha : ∀ n, 1 ≤ n → IsA173644 n (a n)) :
    ∀ n, 1 ≤ n → a (n + 14) + a n = 2 * a (n + 7) := by
  intro n hn
  rw [eq_closed _ _ (ha (n + 14) (by omega)), eq_closed _ _ (ha n hn),
    eq_closed _ _ (ha (n + 7) (by omega))]
  have h1 := closed_add_seven n
  have h2 : closed (n + 14) = closed (n + 7) + 2 * step n := by
    rw [show n + 14 = n + 7 + 7 by omega, closed_add_seven, step_add_seven]
  omega

/-! ### Every modulus: sliding `n` by `p` keeps the least step

Found by the swarm in cycle C003 (role prover, strategy helper, on Opus), checked by Lean and
taken in unchanged apart from names. It needs no primes and no closed form: if `(n + d)^2` is
the first square above `n^2` that differs from it by a multiple of `p`, then `(n + p + d)^2`
is the first for `n + p`, because the gap grows by `p (2d)`. -/

/-- `m` is the least positive integer with `n^2 + p m` a square. For `p = 7` this is A173644. -/
def IsLeastSq (p n m : Nat) : Prop :=
  0 < m ∧ IsSquare (n * n + p * m) ∧
    ∀ m', 0 < m' → m' < m → ¬IsSquare (n * n + p * m')

/-- Helper: the gap `x (c + x)` grows strictly with `x`. -/
theorem gap_lt {x y c : Nat} (h : x < y) : x * (c + x) < y * (c + y) := by
  have h1 : x * (c + x) ≤ x * (c + y) := Nat.mul_le_mul (Nat.le_refl x) (by omega)
  have h2 : (x + 1) * (c + y) ≤ y * (c + y) := Nat.mul_le_mul (by omega) (Nat.le_refl _)
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

theorem gap_inj {x y c : Nat} (h : x * (c + x) = y * (c + y)) : x = y := by
  rcases Nat.lt_trichotomy x y with hl | he | hg
  · exact absurd h (Nat.ne_of_lt (gap_lt (c := c) hl))
  · exact he
  · exact absurd h.symm (Nat.ne_of_lt (gap_lt (c := c) hg))

/-- A square above `n * n` is `(n + d)^2`, with gap `d (2n + d)`. -/
theorem sq_step (p n m : Nat) (hpm : 0 < p * m) (hsq : IsSquare (n * n + p * m)) :
    ∃ d, 0 < d ∧ d * (2 * n + d) = p * m := by
  obtain ⟨k, hk⟩ := hsq
  have hkn : n < k := by
    apply Nat.lt_of_not_le
    intro hle
    have : k * k ≤ n * n := Nat.mul_le_mul hle hle
    omega
  obtain ⟨d, rfl⟩ : ∃ d, k = n + d := ⟨k - n, by omega⟩
  have hsplit : (n + d) * (n + d) = n * n + d * (2 * n + d) := by grind
  exact ⟨d, by omega, by omega⟩

theorem step_sq (p n m d : Nat) (h : d * (2 * n + d) = p * m) :
    IsSquare (n * n + p * m) :=
  ⟨n + d, by rw [← h]; grind⟩

theorem least_unique {p n m1 m2 : Nat} (h1 : IsLeastSq p n m1) (h2 : IsLeastSq p n m2) :
    m1 = m2 := by
  obtain ⟨hm1, hs1, hl1⟩ := h1
  obtain ⟨hm2, hs2, hl2⟩ := h2
  rcases Nat.lt_trichotomy m1 m2 with h | h | h
  · exact absurd hs1 (hl2 m1 hm1 h)
  · exact h
  · exact absurd hs2 (hl1 m2 hm2 h)

/-- Moving `n` by `p` keeps the least step `d` and adds `2d` to the least `m`. -/
theorem least_shift (p n m : Nat) (hp : 0 < p) (h : IsLeastSq p n m) :
    ∃ d, d * (2 * n + d) = p * m ∧ IsLeastSq p (n + p) (m + 2 * d) := by
  obtain ⟨hm, hsq, hleast⟩ := h
  obtain ⟨d, _, hdm⟩ := sq_step p n m (Nat.mul_pos hp hm) hsq
  refine ⟨d, hdm, ?_⟩
  refine ⟨by omega, step_sq p (n + p) (m + 2 * d) d ?_, ?_⟩
  · have e1 : d * (2 * (n + p) + d) = d * (2 * n + d) + p * (2 * d) := by grind
    have e2 : p * (m + 2 * d) = p * m + p * (2 * d) := Nat.mul_add _ _ _
    omega
  · intro m' hm' hlt hsq'
    obtain ⟨d', hd', hd'm⟩ := sq_step p (n + p) m' (Nat.mul_pos hp hm') hsq'
    have e1 : d' * (2 * (n + p) + d') = d' * (2 * n + d') + p * (2 * d') := by grind
    have hle : 2 * d' ≤ m' := by
      rcases Nat.lt_or_ge m' (2 * d') with h | h
      · have h3 : p * (m' + 1) ≤ p * (2 * d') := Nat.mul_le_mul (Nat.le_refl p) (by omega)
        rw [Nat.mul_add, Nat.mul_one] at h3
        omega
      · exact h
    obtain ⟨m'', rfl⟩ : ∃ m'', m' = m'' + 2 * d' := ⟨m' - 2 * d', by omega⟩
    have e2 : p * (m'' + 2 * d') = p * m'' + p * (2 * d') := Nat.mul_add _ _ _
    have hgap : d' * (2 * n + d') = p * m'' := by omega
    have hpos : 0 < m'' := by
      apply Nat.pos_of_ne_zero
      intro h0
      subst h0
      have : 0 < d' * (2 * n + d') := Nat.mul_pos hd' (by omega)
      rw [Nat.mul_zero] at hgap
      omega
    have hmm : m ≤ m'' := by
      rcases Nat.lt_or_ge m'' m with h | h
      · exact absurd (step_sq p n m'' d' hgap) (hleast m'' hpos h)
      · exact h
    have hdd : d ≤ d' := by
      rcases Nat.lt_or_ge d' d with h | h
      · have h4 := gap_lt (c := 2 * n) h
        have h5 : p * m ≤ p * m'' := Nat.mul_le_mul (Nat.le_refl p) hmm
        omega
      · exact h
    omega

/-- For every modulus `p ≥ 1`: the least positive `m` with `n^2 + p m` a square satisfies
`a(n + 2p) + a(n) = 2 a(n + p)`. No primality needed. -/
theorem least_square_recurrence (p : Nat) (hp : 0 < p) (a : Nat → Nat)
    (ha : ∀ n, 1 ≤ n → IsLeastSq p n (a n)) :
    ∀ n, 1 ≤ n → a (n + 2 * p) + a n = 2 * a (n + p) := by
  intro n hn
  obtain ⟨d, hd, h1⟩ := least_shift p n (a n) hp (ha n hn)
  have e1 : a (n + p) = a n + 2 * d := least_unique (ha (n + p) (by omega)) h1
  obtain ⟨d2, hd2, h2⟩ := least_shift p (n + p) (a (n + p)) hp (ha (n + p) (by omega))
  have e2 : a (n + p + p) = a (n + p) + 2 * d2 := least_unique (ha (n + p + p) (by omega)) h2
  have hdd : d2 = d := by
    apply gap_inj (c := 2 * (n + p))
    have e3 : d * (2 * (n + p) + d) = d * (2 * n + d) + p * (2 * d) := by grind
    have e4 : p * (a n + 2 * d) = p * a n + p * (2 * d) := Nat.mul_add _ _ _
    rw [e1] at hd2
    omega
  rw [show n + 2 * p = n + p + p by omega, e2]
  omega

/-- A173644 again, as the case `p = 7` of the general theorem (`IsA173644` is `IsLeastSq 7`). -/
theorem a173644_by_sliding (a : Nat → Nat)
    (ha : ∀ n, 1 ≤ n → IsA173644 n (a n)) :
    ∀ n, 1 ≤ n → a (n + 14) + a n = 2 * a (n + 7) := by
  intro n hn
  rw [show n + 14 = n + 2 * 7 by omega]
  exact least_square_recurrence 7 (by decide) a ha n hn

end Semagram.Oeis
