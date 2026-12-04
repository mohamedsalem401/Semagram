/-
Rules 145 and 153 grow by copying themselves: OEIS A270287 counts the ON cells of Rule 145 at stage
2^n - 1, and Lars Blomberg conjectured 47*4^(n-2) - 4*2^n + 1 for n > 2. The entry says Rule 153
gives the same sequence. This proves both at once, by replication. Track the cells that differ
from the blinking background (`E`). At stage 2^k they are four lone dots at distance 2^k on the
axes (`Hyp`). Each dot then replays the whole history from stage 0 inside its own diamond
(`copies`), and at stage 2^(k+1) the four copies merge into four dots twice as far out
(`doubling`). So the differing cells at stage 2^n - 1 quadruple at each doubling: 17*4^(n-2).
Semagram: a270287. Level: fact.

Found by the cycle driver in cycle C011 (role prover, strategy induction, first repair round; see
cycles/C011.md). Shelved as Lean accepted it, with docstrings added. The statement reads the
library's `Semagram.CA` definitions; the proof's own definitions are in `Semagram.CA.A270287P`.

Not new: A. R. Cohen's preprint (Zenodo, 20 Nov 2026) proved A270287 for both rules first
(`a270287_formula`, `a270287_r153_count_eq_145`), by a certified digit automaton. This proof is
independent and argues differently, by the self-similar copies above.
-/
import Semagram.CA

namespace Semagram.CA.A270287

example : Semagram.CA.windowCount (Semagram.CA.stage 145 0) 0 = 1 := by decide
example : Semagram.CA.windowCount (Semagram.CA.stage 145 1) 1 = 4 := by decide
example : Semagram.CA.windowCount (Semagram.CA.stage 153 1) 1 = 4 := by decide

example : Semagram.CA.windowCount (Semagram.CA.stage 145 3) 3 = 32 := by decide
example : Semagram.CA.windowCount (Semagram.CA.stage 153 3) 3 = 32 := by decide

end Semagram.CA.A270287

namespace Semagram.CA.A270287P

open Semagram.CA Semagram.Telescope

/-- The blinking background: OFF at even stages, ON at odd ones. -/
def bg : Nat → Bool
  | 0 => false
  | t + 1 => !bg t

/-- The cells of stage t that differ from the background. -/
def E (r t : Nat) (x y : Int) : Bool := stage r t x y != bg t

/-- One step of rule `r`, read on the differences from a background of colour `b`. -/
def dstep (r : Nat) (b : Bool) (f : Int → Int → Bool) (x y : Int) : Bool :=
  step r (fun u v => f u v != b) x y != !b

/-- The rule's table on differences: a cell's next difference from its own and its four
    neighbours' differences. -/
def tbl (r : Nat) (b o a1 a2 a3 a4 : Bool) : Bool :=
  r.testBit (bitOf (o != b) + 2 * (bitOf (a1 != b) + bitOf (a2 != b) + bitOf (a3 != b)
    + bitOf (a4 != b))) != !b

/-- (x, y) lies outside the diamond |x| + |y| ≤ t. -/
def far (t : Nat) (x y : Int) : Prop :=
  (t : Int) < x + y ∨ (t : Int) < x - y ∨ (t : Int) < y - x ∨ (t : Int) < -x - y

/-- Four copies of `g`, shifted by N along each axis. -/
def quad (g : Int → Int → Bool) (N : Int) (x y : Int) : Bool :=
  g (x - N) y || g (x + N) y || g x (y - N) || g x (y + N)

/-- The differing cells of stage t in the square |x|, |y| ≤ R. -/
def dc (r t R : Nat) : Nat :=
  sumRange (fun i => sumRange (fun j => bitOf (E r t ((i : Int) - R) ((j : Int) - R)))
    (2 * R + 1)) (2 * R + 1)

/-- At stage N the differing cells are four lone dots, at distance N on the axes. -/
def Hyp (r N : Nat) : Prop := ∀ x y : Int, E r N x y = quad origin (N : Int) x y

theorem fcongr (g : Int → Int → Bool) {a a' b b' : Int} (h1 : a = a') (h2 : b = b') :
    g a b = g a' b' := by rw [h1, h2]

theorem bool_ext {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd (h.mpr rfl) (by decide)
  · exact absurd (h.mp rfl) (by decide)
  · rfl

theorem bne_bne (a b : Bool) : ((a != b) != b) = a := by cases a <;> cases b <;> rfl

theorem dstep_eq (r : Nat) (b : Bool) (f : Int → Int → Bool) (x y : Int) :
    dstep r b f x y = tbl r b (f x y) (f (x + 1) y) (f (x - 1) y) (f x (y + 1)) (f x (y - 1)) :=
  rfl

theorem E_succ (r t : Nat) (x y : Int) : E r (t + 1) x y = dstep r (bg t) (E r t) x y := by
  have hs : stage r t = fun u v => E r t u v != bg t := by
    funext u v
    simp only [E, bne_bne]
  show (step r (stage r t) x y != !bg t) = (step r (fun u v => E r t u v != bg t) x y != !bg t)
  rw [hs]

theorem E_zero (r : Nat) (x y : Int) : E r 0 x y = origin x y := by
  show (origin x y != false) = origin x y
  generalize origin x y = b
  cases b <;> rfl

theorem E_zero_fun (r : Nat) : E r 0 = origin := funext fun x => funext fun y => E_zero r x y

theorem bg_add_two (t : Nat) : bg (t + 2) = bg t := by
  show (!(!bg t)) = bg t
  cases bg t <;> rfl

theorem bg_even : ∀ m j, bg (2 * m + j) = bg j := by
  intro m
  induction m with
  | zero => intro j; rw [Nat.mul_zero, Nat.zero_add]
  | succ m ih =>
    intro j
    rw [show 2 * (m + 1) + j = (2 * m + j) + 2 by omega, bg_add_two, ih]

/-! The few table facts the proof uses, each checked for both rules. -/

section tables
variable (r : Nat) (hr : r = 145 ∨ r = 153)
include hr

theorem T_quiet (b : Bool) : tbl r b false false false false false = false := by
  rcases hr with rfl | rfl <;> cases b <;> decide

theorem T_pair (a e : Bool) : tbl r true false a e e a = false := by
  rcases hr with rfl | rfl <;> cases a <;> cases e <;> decide

theorem T_eq (a c : Bool) (h : tbl r true false a false false c = false) : a = c := by
  rcases hr with rfl | rfl <;> cases a <;> cases c <;> first | rfl | exact absurd h (by decide)

theorem T_eq' (a c : Bool) (h : tbl r true false false a c false = false) : a = c := by
  rcases hr with rfl | rfl <;> cases a <;> cases c <;> first | rfl | exact absurd h (by decide)

theorem T_tip1 (a : Bool) (h : tbl r true false false a false false = true) : a = true := by
  rcases hr with rfl | rfl <;> cases a <;> first | rfl | exact absurd h (by decide)

theorem T_tip2 (a : Bool) (h : tbl r true false a false false false = true) : a = true := by
  rcases hr with rfl | rfl <;> cases a <;> first | rfl | exact absurd h (by decide)

theorem T_tip3 (a : Bool) (h : tbl r true false false false false a = true) : a = true := by
  rcases hr with rfl | rfl <;> cases a <;> first | rfl | exact absurd h (by decide)

theorem T_tip4 (a : Bool) (h : tbl r true false false false a false = true) : a = true := by
  rcases hr with rfl | rfl <;> cases a <;> first | rfl | exact absurd h (by decide)

theorem T_corner : tbl r true false false true false true = false := by
  rcases hr with rfl | rfl <;> decide

end tables

theorem tbl_swap12 (r : Nat) (b o a1 a2 a3 a4 : Bool) :
    tbl r b o a1 a2 a3 a4 = tbl r b o a2 a1 a3 a4 := by
  have h : bitOf (o != b) + 2 * (bitOf (a1 != b) + bitOf (a2 != b) + bitOf (a3 != b)
      + bitOf (a4 != b)) = bitOf (o != b) + 2 * (bitOf (a2 != b) + bitOf (a1 != b)
      + bitOf (a3 != b) + bitOf (a4 != b)) := by omega
  unfold tbl
  rw [h]

theorem tbl_swap34 (r : Nat) (b o a1 a2 a3 a4 : Bool) :
    tbl r b o a1 a2 a3 a4 = tbl r b o a1 a2 a4 a3 := by
  have h : bitOf (o != b) + 2 * (bitOf (a1 != b) + bitOf (a2 != b) + bitOf (a3 != b)
      + bitOf (a4 != b)) = bitOf (o != b) + 2 * (bitOf (a1 != b) + bitOf (a2 != b)
      + bitOf (a4 != b) + bitOf (a3 != b)) := by omega
  unfold tbl
  rw [h]

theorem dstep_local (r : Nat) (b : Bool) (F g : Int → Int → Bool) (x y a c : Int)
    (h0 : F x y = g (x - a) (y - c)) (h1 : F (x + 1) y = g (x - a + 1) (y - c))
    (h2 : F (x - 1) y = g (x - a - 1) (y - c)) (h3 : F x (y + 1) = g (x - a) (y - c + 1))
    (h4 : F x (y - 1) = g (x - a) (y - c - 1)) :
    dstep r b F x y = dstep r b g (x - a) (y - c) := by
  rw [dstep_eq, dstep_eq, h0, h1, h2, h3, h4]

theorem dstep_cone (r : Nat) (hr : r = 145 ∨ r = 153) (b : Bool) (g : Int → Int → Bool) (t : Nat)
    (hg : ∀ u v, far t u v → g u v = false) :
    ∀ u v, far (t + 1) u v → dstep r b g u v = false := by
  intro u v h
  unfold far at h
  rw [dstep_eq, hg u v (by unfold far; omega), hg (u + 1) v (by unfold far; omega),
    hg (u - 1) v (by unfold far; omega), hg u (v + 1) (by unfold far; omega),
    hg u (v - 1) (by unfold far; omega)]
  exact T_quiet r hr b

/-- Nothing differs outside the diamond |x| + |y| ≤ t. -/
theorem cone (r : Nat) (hr : r = 145 ∨ r = 153) : ∀ t x y, far t x y → E r t x y = false := by
  intro t
  induction t with
  | zero =>
    intro x y h
    unfold far at h
    rw [E_zero]
    unfold origin
    by_cases hx : x = 0
    · rw [ca_beq_false (show y ≠ 0 by omega), Bool.and_false]
    · rw [ca_beq_false hx, Bool.false_and]
  | succ t ih =>
    intro x y h
    have e : E r (t + 1) = dstep r (bg t) (E r t) :=
      funext fun u => funext fun v => E_succ r t u v
    rw [e]
    exact dstep_cone r hr (bg t) (E r t) t ih x y h

theorem symx (r : Nat) : ∀ t x y, E r t (-x) y = E r t x y := by
  intro t
  induction t with
  | zero =>
    intro x y
    rw [E_zero, E_zero]
    unfold origin
    by_cases hx : x = 0
    · rw [ca_beq_true hx, ca_beq_true (show -x = 0 by omega)]
    · rw [ca_beq_false hx, ca_beq_false (show -x ≠ 0 by omega)]
  | succ t ih =>
    intro x y
    have h1 : E r t (-x + 1) y = E r t (x - 1) y := by
      rw [← ih (x - 1) y]; exact fcongr (E r t) (by omega) rfl
    have h2 : E r t (-x - 1) y = E r t (x + 1) y := by
      rw [← ih (x + 1) y]; exact fcongr (E r t) (by omega) rfl
    rw [E_succ, E_succ, dstep_eq, dstep_eq, ih x y, h1, h2, ih x (y + 1), ih x (y - 1)]
    exact tbl_swap12 r _ _ _ _ _ _

theorem symy (r : Nat) : ∀ t x y, E r t x (-y) = E r t x y := by
  intro t
  induction t with
  | zero =>
    intro x y
    rw [E_zero, E_zero]
    unfold origin
    by_cases hy : y = 0
    · rw [ca_beq_true hy, ca_beq_true (show -y = 0 by omega)]
    · rw [ca_beq_false hy, ca_beq_false (show -y ≠ 0 by omega)]
  | succ t ih =>
    intro x y
    have h3 : E r t x (-y + 1) = E r t x (y - 1) := by
      rw [← ih x (y - 1)]; exact fcongr (E r t) rfl (by omega)
    have h4 : E r t x (-y - 1) = E r t x (y + 1) := by
      rw [← ih x (y + 1)]; exact fcongr (E r t) rfl (by omega)
    rw [E_succ, E_succ, dstep_eq, dstep_eq, ih x y, ih (x + 1) y, ih (x - 1) y, h3, h4]
    exact tbl_swap34 r _ _ _ _ _ _

section quads
variable (g : Int → Int → Bool) (T : Nat) (N : Int) (hg : ∀ u v, far T u v → g u v = false)
include hg

theorem qA (u v : Int) (h2 : far T (u + N) v) (h3 : far T u (v - N)) (h4 : far T u (v + N)) :
    quad g N u v = g (u - N) v := by
  unfold quad
  rw [hg _ _ h2, hg _ _ h3, hg _ _ h4]
  simp only [Bool.or_false]

theorem qB (u v : Int) (h1 : far T (u - N) v) (h3 : far T u (v - N)) (h4 : far T u (v + N)) :
    quad g N u v = g (u + N) v := by
  unfold quad
  rw [hg _ _ h1, hg _ _ h3, hg _ _ h4]
  simp only [Bool.or_false, Bool.false_or]

theorem qC (u v : Int) (h1 : far T (u - N) v) (h2 : far T (u + N) v) (h4 : far T u (v + N)) :
    quad g N u v = g u (v - N) := by
  unfold quad
  rw [hg _ _ h1, hg _ _ h2, hg _ _ h4]
  simp only [Bool.or_false, Bool.false_or]

theorem qD (u v : Int) (h1 : far T (u - N) v) (h2 : far T (u + N) v) (h3 : far T u (v - N)) :
    quad g N u v = g u (v + N) := by
  unfold quad
  rw [hg _ _ h1, hg _ _ h2, hg _ _ h3]
  simp only [Bool.or_false, Bool.false_or]

theorem qF (u v : Int) (h1 : far T (u - N) v) (h2 : far T (u + N) v) (h3 : far T u (v - N))
    (h4 : far T u (v + N)) : quad g N u v = false := by
  unfold quad
  rw [hg _ _ h1, hg _ _ h2, hg _ _ h3, hg _ _ h4]
  rfl

end quads

theorem dstep_quad (r : Nat) (hr : r = 145 ∨ r = 153) (b : Bool) (g : Int → Int → Bool)
    (t N : Nat) (hg : ∀ u v, far t u v → g u v = false) (hN : t + 1 < N) (x y : Int) :
    dstep r b (quad g N) x y = quad (dstep r b g) N x y := by
  have hg' := dstep_cone r hr b g t hg
  by_cases hA : far (t + 1) (x - N) y
  · by_cases hB : far (t + 1) (x + N) y
    · by_cases hC : far (t + 1) x (y - N)
      · by_cases hD : far (t + 1) x (y + N)
        · rw [qF (dstep r b g) (t + 1) N hg' x y hA hB hC hD]
          unfold far at hA hB hC hD
          rw [dstep_eq,
            qF g t N hg x y (by unfold far; omega) (by unfold far; omega)
              (by unfold far; omega) (by unfold far; omega),
            qF g t N hg (x + 1) y (by unfold far; omega) (by unfold far; omega)
              (by unfold far; omega) (by unfold far; omega),
            qF g t N hg (x - 1) y (by unfold far; omega) (by unfold far; omega)
              (by unfold far; omega) (by unfold far; omega),
            qF g t N hg x (y + 1) (by unfold far; omega) (by unfold far; omega)
              (by unfold far; omega) (by unfold far; omega),
            qF g t N hg x (y - 1) (by unfold far; omega) (by unfold far; omega)
              (by unfold far; omega) (by unfold far; omega)]
          exact T_quiet r hr b
        · rw [qD (dstep r b g) (t + 1) N hg' x y hA hB hC]
          unfold far at hD
          refine (dstep_local r b (quad g N) g x y 0 (-(N : Int)) ?_ ?_ ?_ ?_ ?_).trans
            (fcongr (dstep r b g) (by omega) (by omega))
          · exact (qD g t N hg x y (by unfold far; omega) (by unfold far; omega)
              (by unfold far; omega)).trans (fcongr g (by omega) (by omega))
          · exact (qD g t N hg (x + 1) y (by unfold far; omega) (by unfold far; omega)
              (by unfold far; omega)).trans (fcongr g (by omega) (by omega))
          · exact (qD g t N hg (x - 1) y (by unfold far; omega) (by unfold far; omega)
              (by unfold far; omega)).trans (fcongr g (by omega) (by omega))
          · exact (qD g t N hg x (y + 1) (by unfold far; omega) (by unfold far; omega)
              (by unfold far; omega)).trans (fcongr g (by omega) (by omega))
          · exact (qD g t N hg x (y - 1) (by unfold far; omega) (by unfold far; omega)
              (by unfold far; omega)).trans (fcongr g (by omega) (by omega))
      · unfold far at hC
        rw [qC (dstep r b g) (t + 1) N hg' x y hA hB (by unfold far; omega)]
        refine (dstep_local r b (quad g N) g x y 0 (N : Int) ?_ ?_ ?_ ?_ ?_).trans
          (fcongr (dstep r b g) (by omega) rfl)
        · exact (qC g t N hg x y (by unfold far; omega) (by unfold far; omega)
            (by unfold far; omega)).trans (fcongr g (by omega) rfl)
        · exact (qC g t N hg (x + 1) y (by unfold far; omega) (by unfold far; omega)
            (by unfold far; omega)).trans (fcongr g (by omega) rfl)
        · exact (qC g t N hg (x - 1) y (by unfold far; omega) (by unfold far; omega)
            (by unfold far; omega)).trans (fcongr g (by omega) rfl)
        · exact (qC g t N hg x (y + 1) (by unfold far; omega) (by unfold far; omega)
            (by unfold far; omega)).trans (fcongr g (by omega) (by omega))
        · exact (qC g t N hg x (y - 1) (by unfold far; omega) (by unfold far; omega)
            (by unfold far; omega)).trans (fcongr g (by omega) (by omega))
    · unfold far at hB
      rw [qB (dstep r b g) (t + 1) N hg' x y hA (by unfold far; omega) (by unfold far; omega)]
      refine (dstep_local r b (quad g N) g x y (-(N : Int)) 0 ?_ ?_ ?_ ?_ ?_).trans
        (fcongr (dstep r b g) (by omega) (by omega))
      · exact (qB g t N hg x y (by unfold far; omega) (by unfold far; omega)
          (by unfold far; omega)).trans (fcongr g (by omega) (by omega))
      · exact (qB g t N hg (x + 1) y (by unfold far; omega) (by unfold far; omega)
          (by unfold far; omega)).trans (fcongr g (by omega) (by omega))
      · exact (qB g t N hg (x - 1) y (by unfold far; omega) (by unfold far; omega)
          (by unfold far; omega)).trans (fcongr g (by omega) (by omega))
      · exact (qB g t N hg x (y + 1) (by unfold far; omega) (by unfold far; omega)
          (by unfold far; omega)).trans (fcongr g (by omega) (by omega))
      · exact (qB g t N hg x (y - 1) (by unfold far; omega) (by unfold far; omega)
          (by unfold far; omega)).trans (fcongr g (by omega) (by omega))
  · unfold far at hA
    rw [qA (dstep r b g) (t + 1) N hg' x y (by unfold far; omega) (by unfold far; omega)
      (by unfold far; omega)]
    refine (dstep_local r b (quad g N) g x y (N : Int) 0 ?_ ?_ ?_ ?_ ?_).trans
      (fcongr (dstep r b g) rfl (by omega))
    · exact (qA g t N hg x y (by unfold far; omega) (by unfold far; omega)
        (by unfold far; omega)).trans (fcongr g rfl (by omega))
    · exact (qA g t N hg (x + 1) y (by unfold far; omega) (by unfold far; omega)
        (by unfold far; omega)).trans (fcongr g (by omega) (by omega))
    · exact (qA g t N hg (x - 1) y (by unfold far; omega) (by unfold far; omega)
        (by unfold far; omega)).trans (fcongr g (by omega) (by omega))
    · exact (qA g t N hg x (y + 1) (by unfold far; omega) (by unfold far; omega)
        (by unfold far; omega)).trans (fcongr g rfl (by omega))
    · exact (qA g t N hg x (y - 1) (by unfold far; omega) (by unfold far; omega)
        (by unfold far; omega)).trans (fcongr g rfl (by omega))

/-- From four dots at stage N, stage N + j is four shifted copies of stage j, for j < N. -/
theorem copies (r : Nat) (hr : r = 145 ∨ r = 153) (N : Nat) (hbg : ∀ j, bg (N + j) = bg j)
    (H : Hyp r N) : ∀ j, j < N → ∀ x y, E r (N + j) x y = quad (E r j) N x y := by
  intro j
  induction j with
  | zero => intro _ x y; rw [Nat.add_zero, H, E_zero_fun]
  | succ j ih =>
    intro hj x y
    have hF : E r (N + j) = quad (E r j) N :=
      funext fun u => funext fun v => ih (by omega) u v
    have hS : E r (j + 1) = dstep r (bg j) (E r j) :=
      funext fun u => funext fun v => E_succ r j u v
    have e : E r (N + (j + 1)) x y = dstep r (bg j) (E r (N + j)) x y := by
      rw [← hbg j]; exact E_succ r (N + j) x y
    rw [e, hF, dstep_quad r hr (bg j) (E r j) j N (cone r hr j) (by omega) x y, hS]

theorem quad_origin_iff (N x y : Int) : quad origin N x y = true ↔
    ((x - N = 0 ∧ y = 0) ∨ (x + N = 0 ∧ y = 0) ∨ (x = 0 ∧ y - N = 0) ∨ (x = 0 ∧ y + N = 0)) := by
  unfold quad origin
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc]

theorem quad_origin_false (N x y : Int)
    (h : ¬((x - N = 0 ∧ y = 0) ∨ (x + N = 0 ∧ y = 0) ∨ (x = 0 ∧ y - N = 0) ∨
      (x = 0 ∧ y + N = 0))) : quad origin N x y = false := by
  cases hq : quad origin N x y
  · rfl
  · exact absurd ((quad_origin_iff N x y).mp hq) h

/-- At stage 2N the four copies merge into four dots at distance 2N. -/
theorem doubling (r : Nat) (hr : r = 145 ∨ r = 153) (M N : Nat) (hN : N = M + 1)
    (hbg : ∀ j, bg (N + j) = bg j) (hbM : bg M = true) (H : Hyp r N)
    (CL : ∀ x y, E r (N + M) x y = quad (E r M) N x y) : Hyp r (N + M + 1) := by
  have hc : ∀ u v, far M u v → E r M u v = false := cone r hr M
  have hEN : ∀ u v, E r N u v = dstep r true (E r M) u v := by
    intro u v; rw [hN, E_succ, hbM]
  have hF : E r (N + M) = quad (E r M) N := funext fun u => funext fun v => CL u v
  have hE2 : ∀ u v, E r (N + M + 1) u v = dstep r true (quad (E r M) N) u v := by
    intro u v; rw [E_succ, hbg M, hbM, hF]
  have tip : ∀ u v : Int, ((u - N = 0 ∧ v = 0) ∨ (u + N = 0 ∧ v = 0) ∨ (u = 0 ∧ v - N = 0) ∨
      (u = 0 ∧ v + N = 0)) → E r N u v = true := fun u v h => by
    rw [H u v]; exact (quad_origin_iff _ _ _).mpr h
  have notip : ∀ u v : Int, ¬((u - N = 0 ∧ v = 0) ∨ (u + N = 0 ∧ v = 0) ∨ (u = 0 ∧ v - N = 0) ∨
      (u = 0 ∧ v + N = 0)) → E r N u v = false := fun u v h => by
    rw [H u v]; exact quad_origin_false _ _ _ h
  have tA : ∀ u v : Int, u = (N : Int) - 1 → v = 0 → E r M u v = true := by
    intro u v hu hv
    have h := tip (N : Int) 0 (by omega)
    rw [hEN, dstep_eq, hc (N : Int) 0 (by unfold far; omega),
      hc ((N : Int) + 1) 0 (by unfold far; omega), hc (N : Int) (0 + 1) (by unfold far; omega),
      hc (N : Int) (0 - 1) (by unfold far; omega)] at h
    rw [fcongr (E r M) hu hv]; exact T_tip1 r hr _ h
  have tB : ∀ u v : Int, u = -(N : Int) + 1 → v = 0 → E r M u v = true := by
    intro u v hu hv
    have h := tip (-(N : Int)) 0 (by omega)
    rw [hEN, dstep_eq, hc (-(N : Int)) 0 (by unfold far; omega),
      hc (-(N : Int) - 1) 0 (by unfold far; omega),
      hc (-(N : Int)) (0 + 1) (by unfold far; omega),
      hc (-(N : Int)) (0 - 1) (by unfold far; omega)] at h
    rw [fcongr (E r M) hu hv]; exact T_tip2 r hr _ h
  have tC : ∀ u v : Int, u = 0 → v = (N : Int) - 1 → E r M u v = true := by
    intro u v hu hv
    have h := tip 0 (N : Int) (by omega)
    rw [hEN, dstep_eq, hc 0 (N : Int) (by unfold far; omega),
      hc (0 + 1) (N : Int) (by unfold far; omega), hc (0 - 1) (N : Int) (by unfold far; omega),
      hc 0 ((N : Int) + 1) (by unfold far; omega)] at h
    rw [fcongr (E r M) hu hv]; exact T_tip3 r hr _ h
  have tD : ∀ u v : Int, u = 0 → v = -(N : Int) + 1 → E r M u v = true := by
    intro u v hu hv
    have h := tip 0 (-(N : Int)) (by omega)
    rw [hEN, dstep_eq, hc 0 (-(N : Int)) (by unfold far; omega),
      hc (0 + 1) (-(N : Int)) (by unfold far; omega),
      hc (0 - 1) (-(N : Int)) (by unfold far; omega),
      hc 0 (-(N : Int) - 1) (by unfold far; omega)] at h
    rw [fcongr (E r M) hu hv]; exact T_tip4 r hr _ h
  have q1 : ∀ x y : Int, 0 ≤ x → 0 ≤ y →
      E r (N + M + 1) x y = quad origin ((N + M + 1 : Nat) : Int) x y := by
    intro x y hx hy
    rw [hE2]
    by_cases hI : far N x (y - N)
    · unfold far at hI
      rw [dstep_local r true (quad (E r M) N) (E r M) x y (N : Int) 0
        ((qA (E r M) M N hc x y (by unfold far; omega) (by unfold far; omega)
          (by unfold far; omega)).trans (fcongr (E r M) rfl (by omega)))
        ((qA (E r M) M N hc (x + 1) y (by unfold far; omega) (by unfold far; omega)
          (by unfold far; omega)).trans (fcongr (E r M) (by omega) (by omega)))
        ((qA (E r M) M N hc (x - 1) y (by unfold far; omega) (by unfold far; omega)
          (by unfold far; omega)).trans (fcongr (E r M) (by omega) (by omega)))
        ((qA (E r M) M N hc x (y + 1) (by unfold far; omega) (by unfold far; omega)
          (by unfold far; omega)).trans (fcongr (E r M) rfl (by omega)))
        ((qA (E r M) M N hc x (y - 1) (by unfold far; omega) (by unfold far; omega)
          (by unfold far; omega)).trans (fcongr (E r M) rfl (by omega)))]
      rw [← hEN, H]
      apply bool_ext
      rw [quad_origin_iff, quad_origin_iff]
      constructor <;> intro h <;> omega
    · by_cases hII : far N (x - N) y
      · unfold far at hII
        rw [dstep_local r true (quad (E r M) N) (E r M) x y 0 (N : Int)
          ((qC (E r M) M N hc x y (by unfold far; omega) (by unfold far; omega)
            (by unfold far; omega)).trans (fcongr (E r M) (by omega) rfl))
          ((qC (E r M) M N hc (x + 1) y (by unfold far; omega) (by unfold far; omega)
            (by unfold far; omega)).trans (fcongr (E r M) (by omega) rfl))
          ((qC (E r M) M N hc (x - 1) y (by unfold far; omega) (by unfold far; omega)
            (by unfold far; omega)).trans (fcongr (E r M) (by omega) rfl))
          ((qC (E r M) M N hc x (y + 1) (by unfold far; omega) (by unfold far; omega)
            (by unfold far; omega)).trans (fcongr (E r M) (by omega) (by omega)))
          ((qC (E r M) M N hc x (y - 1) (by unfold far; omega) (by unfold far; omega)
            (by unfold far; omega)).trans (fcongr (E r M) (by omega) (by omega)))]
        rw [← hEN, H]
        apply bool_ext
        rw [quad_origin_iff, quad_origin_iff]
        unfold far at hI
        constructor <;> intro h <;> omega
      · unfold far at hI hII
        have hd : y = x := by omega
        by_cases hx0 : x = 0
        · rw [dstep_eq,
            qF (E r M) M N hc x y (by unfold far; omega) (by unfold far; omega)
              (by unfold far; omega) (by unfold far; omega),
            qA (E r M) M N hc (x + 1) y (by unfold far; omega) (by unfold far; omega)
              (by unfold far; omega),
            qB (E r M) M N hc (x - 1) y (by unfold far; omega) (by unfold far; omega)
              (by unfold far; omega),
            qC (E r M) M N hc x (y + 1) (by unfold far; omega) (by unfold far; omega)
              (by unfold far; omega),
            qD (E r M) M N hc x (y - 1) (by unfold far; omega) (by unfold far; omega)
              (by unfold far; omega),
            tB _ _ (by omega) (by omega), tA _ _ (by omega) (by omega),
            tD _ _ (by omega) (by omega), tC _ _ (by omega) (by omega),
            quad_origin_false _ _ _ (by omega)]
          exact T_pair r hr true true
        · by_cases hxN : x = N
          · rw [dstep_eq,
              qF (E r M) M N hc x y (by unfold far; omega) (by unfold far; omega)
                (by unfold far; omega) (by unfold far; omega),
              qF (E r M) M N hc (x + 1) y (by unfold far; omega) (by unfold far; omega)
                (by unfold far; omega) (by unfold far; omega),
              qC (E r M) M N hc (x - 1) y (by unfold far; omega) (by unfold far; omega)
                (by unfold far; omega),
              qF (E r M) M N hc x (y + 1) (by unfold far; omega) (by unfold far; omega)
                (by unfold far; omega) (by unfold far; omega),
              qA (E r M) M N hc x (y - 1) (by unfold far; omega) (by unfold far; omega)
                (by unfold far; omega),
              tA _ _ (by omega) (by omega), tC _ _ (by omega) (by omega),
              quad_origin_false _ _ _ (by omega)]
            exact T_corner r hr
          · have hEq1 : E r M (x + 1 - N) y = E r M (x - N) (y - 1) := by
              have h := notip (x - N) y (by omega)
              rw [hEN, dstep_eq, hc (x - N) y (by unfold far; omega),
                hc (x - N - 1) y (by unfold far; omega),
                hc (x - N) (y + 1) (by unfold far; omega)] at h
              rw [fcongr (E r M) (show x + 1 - (N : Int) = x - N + 1 by omega) rfl]
              exact T_eq r hr _ _ h
            have hEq2 : E r M (x - 1) (y - N) = E r M x (y + 1 - N) := by
              have h := notip x (y - N) (by omega)
              rw [hEN, dstep_eq, hc x (y - N) (by unfold far; omega),
                hc (x + 1) (y - N) (by unfold far; omega),
                hc x (y - N - 1) (by unfold far; omega)] at h
              rw [fcongr (E r M) rfl (show y + 1 - (N : Int) = y - N + 1 by omega)]
              exact T_eq' r hr _ _ h
            rw [dstep_eq,
              qF (E r M) M N hc x y (by unfold far; omega) (by unfold far; omega)
                (by unfold far; omega) (by unfold far; omega),
              qA (E r M) M N hc (x + 1) y (by unfold far; omega) (by unfold far; omega)
                (by unfold far; omega),
              qC (E r M) M N hc (x - 1) y (by unfold far; omega) (by unfold far; omega)
                (by unfold far; omega),
              qC (E r M) M N hc x (y + 1) (by unfold far; omega) (by unfold far; omega)
                (by unfold far; omega),
              qA (E r M) M N hc x (y - 1) (by unfold far; omega) (by unfold far; omega)
                (by unfold far; omega),
              hEq1, hEq2, quad_origin_false _ _ _ (by omega)]
            exact T_pair r hr _ _
  intro x y
  have nx : ∀ K : Int, ∀ u v : Int, quad origin K (-u) v = quad origin K u v := by
    intro K u v; apply bool_ext; rw [quad_origin_iff, quad_origin_iff]
    constructor <;> intro h <;> omega
  have ny : ∀ K : Int, ∀ u v : Int, quad origin K u (-v) = quad origin K u v := by
    intro K u v; apply bool_ext; rw [quad_origin_iff, quad_origin_iff]
    constructor <;> intro h <;> omega
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · exact q1 x y hx hy
  · rw [← symy r _ x y, q1 x (-y) hx (by omega), ny]
  · rw [← symx r _ x y, q1 (-x) y (by omega) hy, nx]
  · rw [← symx r _ x y, ← symy r _ (-x) y, q1 (-x) (-y) (by omega) (by omega), ny, nx]

theorem src_congr (f g : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    show sumRange f m + f m = sumRange g m + g m
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem src_split (f : Nat → Nat) (a b : Nat) :
    sumRange f (a + b) = sumRange f a + sumRange (fun k => f (a + k)) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    show sumRange f (a + b) + f (a + b) = sumRange f a + (sumRange (fun k => f (a + k)) b + f (a + b))
    rw [ih]
    omega

theorem src_zero (f : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i = 0) : sumRange f n = 0 := by
  have := winSumConst f 0 n h
  rw [Nat.zero_mul] at this
  exact this

theorem src_add4 (f1 f2 f3 f4 : Nat → Nat) (n : Nat) :
    sumRange f1 n + sumRange f2 n + sumRange f3 n + sumRange f4 n =
      sumRange (fun i => f1 i + f2 i + f3 i + f4 i) n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    show sumRange f1 m + f1 m + (sumRange f2 m + f2 m) + (sumRange f3 m + f3 m) +
      (sumRange f4 m + f4 m) = sumRange (fun i => f1 i + f2 i + f3 i + f4 i) m +
      (f1 m + f2 m + f3 m + f4 m)
    rw [← ih]
    omega

theorem shift1 (f : Nat → Nat) (g : Int → Nat) (R A B n : Nat) (off : Int)
    (hn : n = A + (2 * R + 1) + B) (hoff : off = (A : Int) + R)
    (hf : ∀ i, f i = g ((i : Int) - off))
    (hz : ∀ z : Int, (z < -(R : Int) ∨ (R : Int) < z) → g z = 0) :
    sumRange f n = sumRange (fun k => g ((k : Int) - R)) (2 * R + 1) := by
  subst hn
  have e1 := src_split f (A + (2 * R + 1)) B
  have e2 := src_split f A (2 * R + 1)
  have z1 : sumRange f A = 0 := src_zero f A (fun i hi => by rw [hf]; exact hz _ (by omega))
  have z2 : sumRange (fun k => f (A + (2 * R + 1) + k)) B = 0 :=
    src_zero _ B (fun i _ => by
      show f (A + (2 * R + 1) + i) = 0
      rw [hf]; exact hz _ (by omega))
  have m : sumRange (fun k => f (A + k)) (2 * R + 1) =
      sumRange (fun k => g ((k : Int) - R)) (2 * R + 1) :=
    src_congr _ _ _ (fun k _ => by
      show f (A + k) = g ((k : Int) - R)
      rw [hf]; exact congrArg g (by omega))
  omega

theorem bitOf_quad (g : Int → Int → Bool) (T N : Nat) (hg : ∀ u v, far T u v → g u v = false)
    (hTN : T < N) (x y : Int) : bitOf (quad g N x y) = bitOf (g (x - N) y) + bitOf (g (x + N) y)
      + bitOf (g x (y - N)) + bitOf (g x (y + N)) := by
  by_cases hA : far T (x - N) y
  · by_cases hB : far T (x + N) y
    · by_cases hC : far T x (y - N)
      · by_cases hD : far T x (y + N)
        · rw [qF g T N hg x y hA hB hC hD, hg _ _ hA, hg _ _ hB, hg _ _ hC, hg _ _ hD]; rfl
        · rw [qD g T N hg x y hA hB hC, hg _ _ hA, hg _ _ hB, hg _ _ hC]
          simp only [bitOf_ff, Nat.zero_add]
      · unfold far at hC
        have hD : far T x (y + N) := by unfold far; omega
        rw [qC g T N hg x y hA hB hD, hg _ _ hA, hg _ _ hB, hg _ _ hD]
        simp only [bitOf_ff, Nat.zero_add, Nat.add_zero]
    · unfold far at hB
      have hC : far T x (y - N) := by unfold far; omega
      have hD : far T x (y + N) := by unfold far; omega
      rw [qB g T N hg x y hA hC hD, hg _ _ hA, hg _ _ hC, hg _ _ hD]
      simp only [bitOf_ff, Nat.zero_add, Nat.add_zero]
  · unfold far at hA
    have hB : far T (x + N) y := by unfold far; omega
    have hC : far T x (y - N) := by unfold far; omega
    have hD : far T x (y + N) := by unfold far; omega
    rw [qA g T N hg x y hB hC hD, hg _ _ hB, hg _ _ hC, hg _ _ hD]
    simp only [bitOf_ff, Nat.add_zero]

/-- Four disjoint copies hold four times as many differing cells. -/
theorem count4 (r : Nat) (hr : r = 145 ∨ r = 153) (M N S : Nat) (hN : N = M + 1)
    (hS : S = N + M) (CL : ∀ x y, E r S x y = quad (E r M) N x y) :
    dc r S S = 4 * dc r M M := by
  have hc : ∀ u v, far M u v → E r M u v = false := cone r hr M
  have hzi : ∀ x z : Int, (z < -(M : Int) ∨ (M : Int) < z) → bitOf (E r M x z) = 0 := by
    intro x z hz
    rw [hc x z (by unfold far; omega)]; rfl
  have zrow : ∀ x : Int, (x < -(M : Int) ∨ (M : Int) < x) →
      sumRange (fun k => bitOf (E r M x ((k : Int) - M))) (2 * M + 1) = 0 := fun x hx =>
    src_zero _ _ (fun k _ => by
      show bitOf (E r M x ((k : Int) - M)) = 0
      rw [hc _ _ (by unfold far; omega)]; rfl)
  have in0 : ∀ x : Int, sumRange (fun j => bitOf (E r M x ((j : Int) - S))) (2 * S + 1) =
      sumRange (fun k => bitOf (E r M x ((k : Int) - M))) (2 * M + 1) := fun x =>
    shift1 _ (fun z => bitOf (E r M x z)) M N N (2 * S + 1) (S : Int) (by omega) (by omega)
      (fun j => rfl) (hzi x)
  have inP : ∀ x : Int, sumRange (fun j => bitOf (E r M x ((j : Int) - S - N))) (2 * S + 1) =
      sumRange (fun k => bitOf (E r M x ((k : Int) - M))) (2 * M + 1) := fun x =>
    shift1 _ (fun z => bitOf (E r M x z)) M (2 * N) 0 (2 * S + 1) ((S : Int) + N)
      (by omega) (by omega)
      (fun j => congrArg bitOf (fcongr (E r M) rfl (by omega))) (hzi x)
  have inM : ∀ x : Int, sumRange (fun j => bitOf (E r M x ((j : Int) - S + N))) (2 * S + 1) =
      sumRange (fun k => bitOf (E r M x ((k : Int) - M))) (2 * M + 1) := fun x =>
    shift1 _ (fun z => bitOf (E r M x z)) M 0 (2 * N) (2 * S + 1) ((S : Int) - N)
      (by omega) (by omega)
      (fun j => congrArg bitOf (fcongr (E r M) rfl (by omega))) (hzi x)
  have split : dc r S S =
      sumRange (fun i => sumRange (fun j => bitOf (E r M ((i : Int) - S - N) ((j : Int) - S)))
        (2 * S + 1)) (2 * S + 1) +
      sumRange (fun i => sumRange (fun j => bitOf (E r M ((i : Int) - S + N) ((j : Int) - S)))
        (2 * S + 1)) (2 * S + 1) +
      sumRange (fun i => sumRange (fun j => bitOf (E r M ((i : Int) - S) ((j : Int) - S - N)))
        (2 * S + 1)) (2 * S + 1) +
      sumRange (fun i => sumRange (fun j => bitOf (E r M ((i : Int) - S) ((j : Int) - S + N)))
        (2 * S + 1)) (2 * S + 1) := by
    unfold dc
    rw [src_add4]
    apply src_congr
    intro i _
    rw [src_add4]
    apply src_congr
    intro j _
    rw [CL]
    exact bitOf_quad (E r M) M N hc (by omega) _ _
  have p1 : sumRange (fun i => sumRange (fun j => bitOf (E r M ((i : Int) - S - N)
      ((j : Int) - S))) (2 * S + 1)) (2 * S + 1) = dc r M M :=
    shift1 _ (fun x => sumRange (fun k => bitOf (E r M x ((k : Int) - M))) (2 * M + 1))
      M (2 * N) 0 (2 * S + 1) ((S : Int) + N) (by omega) (by omega)
      (fun i => (in0 ((i : Int) - S - N)).trans
        (congrArg (fun x => sumRange (fun k => bitOf (E r M x ((k : Int) - M))) (2 * M + 1))
          (show (i : Int) - S - N = (i : Int) - ((S : Int) + N) by omega))) zrow
  have p2 : sumRange (fun i => sumRange (fun j => bitOf (E r M ((i : Int) - S + N)
      ((j : Int) - S))) (2 * S + 1)) (2 * S + 1) = dc r M M :=
    shift1 _ (fun x => sumRange (fun k => bitOf (E r M x ((k : Int) - M))) (2 * M + 1))
      M 0 (2 * N) (2 * S + 1) ((S : Int) - N) (by omega) (by omega)
      (fun i => (in0 ((i : Int) - S + N)).trans
        (congrArg (fun x => sumRange (fun k => bitOf (E r M x ((k : Int) - M))) (2 * M + 1))
          (show (i : Int) - S + N = (i : Int) - ((S : Int) - N) by omega))) zrow
  have p3 : sumRange (fun i => sumRange (fun j => bitOf (E r M ((i : Int) - S)
      ((j : Int) - S - N))) (2 * S + 1)) (2 * S + 1) = dc r M M :=
    shift1 _ (fun x => sumRange (fun k => bitOf (E r M x ((k : Int) - M))) (2 * M + 1))
      M N N (2 * S + 1) (S : Int) (by omega) (by omega)
      (fun i => inP ((i : Int) - S)) zrow
  have p4 : sumRange (fun i => sumRange (fun j => bitOf (E r M ((i : Int) - S)
      ((j : Int) - S + N))) (2 * S + 1)) (2 * S + 1) = dc r M M :=
    shift1 _ (fun x => sumRange (fun k => bitOf (E r M x ((k : Int) - M))) (2 * M + 1))
      M N N (2 * S + 1) (S : Int) (by omega) (by omega)
      (fun i => inM ((i : Int) - S)) zrow
  rw [split, p1, p2, p3, p4]
  omega

theorem bit_pair (b : Bool) : bitOf b + bitOf (b != true) = 1 := by cases b <;> rfl

/-- At an odd stage each cell of the window is either ON or differing. -/
theorem window_split (r s : Nat) (hs : bg s = true) :
    windowCount (stage r s) s + dc r s s = (2 * s + 1) * (2 * s + 1) := by
  unfold windowCount dc
  rw [← sumRange_add]
  apply winSumConst
  intro i _
  show sumRange (fun j => bitOf (stage r s ((i : Int) - s) ((j : Int) - s))) (2 * s + 1) +
    sumRange (fun j => bitOf (E r s ((i : Int) - s) ((j : Int) - s))) (2 * s + 1) = 2 * s + 1
  rw [← sumRange_add]
  have h := winSumConst (fun j => bitOf (stage r s ((i : Int) - s) ((j : Int) - s)) +
    bitOf (E r s ((i : Int) - s) ((j : Int) - s))) 1 (2 * s + 1) (fun j _ => by
      show bitOf (stage r s ((i : Int) - s) ((j : Int) - s)) +
        bitOf (stage r s ((i : Int) - s) ((j : Int) - s) != bg s) = 1
      rw [hs]; exact bit_pair _)
  rw [Nat.one_mul] at h
  exact h

/-- Stage 4 is four dots at distance 4, checked cell by cell. -/
theorem base4 (r : Nat) (hr : r = 145 ∨ r = 153) : Hyp r 4 := by
  intro x y
  by_cases hb : -4 ≤ x ∧ x ≤ 4 ∧ -4 ≤ y ∧ y ≤ 4
  · have hx : x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
      omega
    have hy : y = -4 ∨ y = -3 ∨ y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by
      omega
    rcases hr with rfl | rfl <;>
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel
  · rw [cone r hr 4 x y (by unfold far; omega), quad_origin_false _ _ _ (by omega)]

/-- Stage 3 has 17 differing cells. -/
theorem dc3 (r : Nat) (hr : r = 145 ∨ r = 153) : dc r 3 3 = 17 := by
  rcases hr with rfl | rfl <;> decide +kernel

/-- Induction on the doublings: with M + 1 = 2^(k+2), stage M + 1 is four dots, and 16 times
    the differing cells at stage M is 17 * 4^(k+2). -/
theorem chain (r : Nat) (hr : r = 145 ∨ r = 153) : ∀ k M, M + 1 = 2 ^ (k + 2) →
    Hyp r (M + 1) ∧ 16 * dc r M M = 17 * 4 ^ (k + 2) := by
  intro k
  induction k with
  | zero =>
    intro M hM
    have h3 : M = 3 := by
      have : (2 : Nat) ^ (0 + 2) = 4 := rfl
      omega
    subst h3
    exact ⟨base4 r hr, by rw [dc3 r hr] <;> decide⟩
  | succ k ih =>
    intro M' hM'
    have hp := pow2_pos (k + 2)
    have e2 : 2 ^ (k + 1 + 2) = 2 ^ (k + 2) * 2 := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, Nat.pow_succ]
    obtain ⟨M, hM⟩ : ∃ M, M + 1 = 2 ^ (k + 2) := ⟨2 ^ (k + 2) - 1, by omega⟩
    obtain ⟨H, D⟩ := ih M hM
    have hMe : M' = M + 1 + M := by omega
    subst hMe
    have hev : M + 1 = 2 * 2 ^ (k + 1) := by
      rw [hM, show k + 2 = (k + 1) + 1 by omega, Nat.pow_succ]; omega
    have hbg : ∀ j, bg (M + 1 + j) = bg j := by
      intro j; rw [hev]; exact bg_even _ j
    have hbM : bg M = true := by
      have h1 : bg (M + 1 + 0) = bg 0 := hbg 0
      have h2 : bg (M + 1 + 0) = !bg M := rfl
      rw [h2] at h1
      revert h1
      generalize bg M = b
      cases b <;> decide
    have CL : ∀ x y, E r (M + 1 + M) x y = quad (E r M) ((M + 1 : Nat) : Int) x y :=
      copies r hr (M + 1) hbg H M (by omega)
    refine ⟨doubling r hr M (M + 1) rfl hbg hbM H CL, ?_⟩
    rw [count4 r hr M (M + 1) (M + 1 + M) rfl rfl CL,
      show k + 1 + 2 = (k + 2) + 1 by omega, Nat.pow_succ]
    omega

/-- Blomberg's formula, multiplied by 16 to avoid subtraction and division. -/
theorem main : ∀ r, (r = 145 ∨ r = 153) → ∀ n s, 3 ≤ n → s + 1 = 2 ^ n →
    16 * windowCount (stage r s) s + 64 * 2 ^ n = 47 * 4 ^ n + 16 := by
  intro r hr n s hn hs
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨_, hD⟩ := chain r hr k s hs
  have e : s + 1 = 2 * 2 ^ (k + 1) + 0 := by
    rw [hs, show k + 2 = (k + 1) + 1 by omega, Nat.pow_succ]; omega
  have hb1 : bg (s + 1) = false := by rw [e, bg_even]; rfl
  have hbs : bg s = true := by
    have h2 : bg (s + 1) = !bg s := rfl
    rw [h2] at hb1
    revert hb1
    generalize bg s = b
    cases b <;> decide
  have hW := window_split r s hbs
  have e1 : (2 * s + 1) * (2 * s + 1) = 4 * (s * s) + 4 * s + 1 := by
    simp only [Nat.two_mul, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  have e2 : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  rw [four_pow, ← hs, e2] at hD
  rw [e1] at hW
  rw [four_pow, ← hs, e2]
  omega

end Semagram.CA.A270287P

/-- OEIS A270287: Rules 145 and 153 have 47*4^(n-2) - 4*2^n + 1 ON cells at stage 2^n - 1,
    for n ≥ 3. -/
theorem Semagram.CA.rule145_conjecture : ∀ r, (r = 145 ∨ r = 153) → ∀ n s, 3 ≤ n →
    s + 1 = 2 ^ n →
    16 * Semagram.CA.windowCount (Semagram.CA.stage r s) s + 64 * 2 ^ n = 47 * 4 ^ n + 16 :=
  Semagram.CA.A270287P.main
