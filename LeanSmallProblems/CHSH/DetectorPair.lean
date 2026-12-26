module
public import LeanSmallProblems.CHSH.DetectorLocal
public import Mathlib.Algebra.Star.CHSH
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination

/-! # A multiplicative CHSH test with a finite length certificate -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Detector

/-- The positive penalty at a Pauli outcome. -/
def sign (z : Bool) : ℝ := if z then -1 else 1

def phase (x y : Bool) : ℝ := if x then sign y else 1

def parity (x y a b : Bool) : ℝ := phase x y * sign a * sign b

def fine (x y a b : Bool) : ℝ := (7 - 3 * parity x y a b) / 5

theorem sign_sq (a : Bool) : sign a ^ 2 = 1 := by unfold sign; split <;> norm_num

theorem phase_sq (x y : Bool) : phase x y ^ 2 = 1 := by
  unfold phase; split
  · exact sign_sq _
  · norm_num

theorem parity_sq (x y a b : Bool) : parity x y a b ^ 2 = 1 := by
  simp [parity, mul_pow, sign_sq, phase_sq]

theorem fine_lb (x y a b : Bool) : 4 / 5 ≤ fine x y a b := by
  unfold fine
  nlinarith [parity_sq x y a b]

theorem four_mul {a b c d : ℝ} (ha : 4 / 5 ≤ a) (hb : 4 / 5 ≤ b)
    (hc : 4 / 5 ≤ c) (hd : 4 / 5 ≤ d) (hs : 22 / 5 ≤ a + b + c + d) :
    1 ≤ a * b * c * d := by
  have h2 : 16 / 25 ≤ a * b := by nlinarith
  have h3 : 64 / 125 ≤ a * b * c := by nlinarith
  linarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
    mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hc),
    mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr hd)]

/-- Mathlib's CHSH identity is applied to the four preassigned scalar signs. -/
theorem fine_four (a b c d : Bool) :
    1 ≤ fine false false a c * fine false true a d *
        fine true false b c * fine true true b d := by
  apply four_mul (fine_lb ..) (fine_lb ..) (fine_lb ..) (fine_lb ..)
  have h := CHSH_id (sign_sq a) (sign_sq b) (sign_sq c) (sign_sq d)
  simp only [fine, parity, phase, show sign true = -1 by simp [sign],
    show sign false = 1 by simp [sign], Bool.false_eq_true, ↓reduceIte]
  linarith [mul_self_nonneg (2 - sign a * sign c - sign a * sign d - sign b * sign c +
    sign b * sign d)]

def block {J : Type*} [Fintype J] (x y : Bool) (a b : J → Bool) :=
  ∏ i, fine x y (a i) (b i)

theorem block_nonneg {J : Type*} [Fintype J] (x y : Bool) (a b : J → Bool) :
    0 ≤ block x y a b :=
  prod_nonneg fun i _ => le_trans (by norm_num) (fine_lb x y (a i) (b i))

theorem block_four {J : Type*} [Fintype J] (a b c d : J → Bool) :
    1 ≤ block false false a c * block false true a d *
        block true false b c * block true true b d := by
  simp only [block, ← prod_mul_distrib]
  exact prod_induction _ (fun z : ℝ => 1 ≤ z)
    (fun _ _ h1 h2 => one_le_mul_of_one_le_of_one_le h1 h2)
    le_rfl (fun i _ => fine_four (a i) (b i) (c i) (d i))

theorem block_detects {J : Type*} [Fintype J] (a b c d : J → Bool) :
    1 ≤ block false false a c ∨ 1 ≤ block false true a d ∨
    1 ≤ block true false b c ∨ 1 ≤ block true true b d := by
  by_contra! h
  have short {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy : y < 1) : x * y < 1 := by
    rcases hx0.eq_or_lt with h0|h0
    · rw [← h0]; simp
    · exact lt_of_lt_of_le (mul_lt_of_lt_one_right h0 hy) hx1
  have h2 : block false false a c * block false true a d < 1 :=
    short (block_nonneg ..) h.1.le h.2.1
  have h3 : block false false a c * block false true a d * block true false b c < 1 :=
    short (mul_nonneg (block_nonneg ..) (block_nonneg ..))
      h2.le h.2.2.1
  exact (not_lt_of_ge (block_four a b c d))
    (short
      (mul_nonneg (mul_nonneg (block_nonneg ..) (block_nonneg ..)) (block_nonneg ..))
      h3.le h.2.2.2)

/-- The two-bit CHSH distribution on a Bell pair. -/
def pairMass (x y : Bool) (out : Bool × Bool) : ℝ :=
  (1 + (Real.sqrt 2 / 2) * parity x y out.1 out.2) / 4

theorem pairMass_nonneg (x y : Bool) (o : Bool × Bool) : 0 ≤ pairMass x y o := by
  have h : (Real.sqrt 2 * parity x y o.1 o.2)^2 = 2 := by
    rw [mul_pow, parity_sq, Real.sq_sqrt (by norm_num), mul_one]
  unfold pairMass
  nlinarith [sq_nonneg (Real.sqrt 2 * parity x y o.1 o.2 + 2)]

theorem pairMass_left (x y a : Bool) : ∑ b, pairMass x y (a, b) = 1 / 2 := by
  simp only [Fintype.sum_bool, pairMass, parity, show sign true = -1 by simp [sign],
    show sign false = 1 by simp [sign]]
  ring

theorem pairMass_right (x y b : Bool) : ∑ a, pairMass x y (a, b) = 1 / 2 := by
  simp only [Fintype.sum_bool, pairMass, parity, show sign true = -1 by simp [sign],
    show sign false = 1 by simp [sign]]
  ring

theorem pairMass_sum (x y : Bool) : ∑ o, pairMass x y o = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [pairMass_left]
  norm_num

def pair (x y : Bool) := Prob.ofWeights (pairMass x y) (pairMass_nonneg x y) (pairMass_sum x y)

theorem pair_fine (x y : Bool) :
    (pair x y).E (fun z => fine x y z.1 z.2) = (7 - 3 * (Real.sqrt 2 / 2)) / 5 := by
  have he (o : Bool × Bool) :
      pairMass x y o * fine x y o.1 o.2 =
      (7 - 3 * (Real.sqrt 2 / 2) + (7 * (Real.sqrt 2 / 2) - 3) * parity x y o.1 o.2) / 20 := by
    unfold pairMass fine
    linear_combination -(3 * Real.sqrt 2 / 40) * parity_sq x y o.1 o.2
  change ∑ o, pairMass x y o * fine x y o.1 o.2 = _
  simp only [he, Fintype.sum_prod_type]
  simp [parity, sign]
  ring

theorem pair_fine_le (x y : Bool) :
    (pair x y).E (fun z => fine x y z.1 z.2) ≤ 49 / 50 := by
  rw [pair_fine]
  nlinarith [Real.sqrt_nonneg (2 : ℝ), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end CHSH.Detector
