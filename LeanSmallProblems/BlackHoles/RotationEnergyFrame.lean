module
public import LeanSmallProblems.BlackHoles.RotationEnergyRadius
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Algebra for the nonlinear twist equation and background constants
All identities use one weighted derivative at a time. For the paired
electromagnetic variables the same real dot product is used throughout.
See notes/rotation-energy.md for the definitions of the physical fields. -/
@[expose] public section
noncomputable section
namespace RotationEnergyFrame
open RotationEnergyRadius

/-- m is the new normalized charge, n its initial value. The two terms
in the first line come from the correction to the twist potential and
from the product of the magnetic potential with the electric derivative. -/
theorem twist_shift (m n P X Y e b De : ℝ) :
    2 * m * (Y * e + P * De) - 4 * ((m * P + b / 2) * (m * X + De / 2) - n ^ 2 * P * X) =
    2 * m * (e * Y - b * X) - b * De - 4 * (m ^ 2 - n ^ 2) * P * X := by
  ring

/-- The drift in div - p does not disappear from the charge-only term. -/
theorem drift (P X Y p q : ℝ) :
    (Y - p * P / 2) * X + P * (p * X / 2 + q * Y) - p * P * X =
    Y * X - p * P * X + P * q * Y := by
  ring

theorem mixed (X Y p q e b de db : ℝ) :
    de * Y + e * (p * Y / 2 - q * X) - db * X - b * (p * X / 2 + q * Y) -
      p * (e * Y - b * X) =
    (de - p * e / 2) * Y - (db - p * b / 2) * X - q * (e * X + b * Y) := by
  ring

/-- Maxwell substitution removes the second derivative of e. -/
theorem eliminate (p b db De Me : ℝ) :
    db * De + b * (Me + p * De / 2) - p * b * De =
    (db - p * b / 2) * De + b * Me := by
  ring

/-- Sum of squares of the skew coefficients in the aligned and transverse frames. -/
theorem frame_bounds (q X Y s : ℝ) (hs : s ^ 2 ≤ 1) :
    2 * (q ^ 2 + 2 * X ^ 2 + 2 * Y ^ 2 + (q / 2) ^ 2) ≤
      4 * (q ^ 2 + X ^ 2 + Y ^ 2) ∧
    2 * ((q / 2) ^ 2 + (s * X) ^ 2 + (s * Y) ^ 2) ≤
      4 * (q ^ 2 + X ^ 2 + Y ^ 2) := by
  constructor
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg X),
      mul_le_mul_of_nonneg_right hs (sq_nonneg Y)]

/-- From energy and background costs to the constants in the recurrence. -/
theorem derivatives {C z : ℝ} (hc : 2 ≤ C) (hz : 0 ≤ z) :
    z + 2 * C * z ≤ 3 * C * z ∧
    (z + 2 * C * z) + (2 * z + 2 * C * z) / 2 ≤ 4 * C * z ∧
    (z + 2 * C * z) + (2 * z + 2 * C * z) ≤ 6 * C * z := by
  have ht := mul_le_mul_of_nonneg_right hc hz
  constructor
  · linarith
  constructor <;> linarith

/-- Linear and quadratic terms of g - q. l includes the magnetic scale. -/
theorem twist_bounds {l z s : ℝ} (hl : 0 ≤ l) (hz : 0 ≤ z) (hs : l + z ≤ s) :
    6 * z + 2 * z + 2 * l ≤ 8 * s ∧
    2 * z * l + 4 * z ^ 2 + l ^ 2 ≤ 4 * s ^ 2 := by
  constructor
  · linarith
  · nlinarith [pow_le_pow_left₀ (add_nonneg hl hz) hs 2, mul_nonneg hz hl]

/-- Logarithm of the background metric, given the elementary exterior upper bound. -/
theorem metric {r h k a L : ℝ} (hh : 0 < h) (hr : h ≤ r) (hk : 0 ≤ k)
    (hL : 0 < L) (hu : L ≤ (r + k) ^ 2 * (1 + a ^ 2 / (r + k) ^ 2) ^ 2) :
    Real.log (L / r ^ 2) ≤
      (2 * k / h + 2 * a ^ 2 / (h * (h + k))) * (h / r) := by
  have hr' := hh.trans_le hr
  have h1 : 0 < 1 + a ^ 2 / (r + k) ^ 2 := by positivity
  have h2 : 0 < (r + k) / r := by positivity
  have hl := Real.log_le_log (show 0 < L / r ^ 2 by positivity)
    (div_le_div_of_nonneg_right hu (sq_nonneg r))
  rw [mul_div_right_comm, ← div_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at hl
  have h3 : a ^ 2 / (r + k) ^ 2 ≤ a ^ 2 / (r * (h + k)) := by
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hr hr'.le]
  have he : (2 * k / h + 2 * a ^ 2 / (h * (h + k))) * (h / r) =
      2 * ((r + k) / r - 1) + 2 * (a ^ 2 / (r * (h + k))) := by
    field_simp
    ring
  rw [he]
  push_cast at hl
  linarith [Real.log_le_sub_one_of_pos h1, Real.log_le_sub_one_of_pos h2]

def W (h k a : ℝ) := 2 * k / h + 2 * a ^ 2 / (h * (h + k))
def Pmax (h k a q : ℝ) := q * |a| / (h + k) ^ 2

def Bounds (h k a q C d : ℝ) : Prop :=
  2 ≤ C ∧ W h k a ≤ C ^ 2 ∧
  2 * q * |a| / (h * (h + k)) + Pmax h k a q * W h k a ≤ C ∧
  1 ≤ d ∧ 4 * Pmax h k a q ≤ d

theorem example_bounds {h : ℝ} (hh : 0 < h) (he : h ^ 2 = 11 / 25) :
    Bounds h (1 - h / 2) (4 / 5) (1 / 2) 2 1 := by
  have h1 : 0.663 < h := by nlinarith
  have h2 : h < 1 := by nlinarith
  have h3 : 0 < 1 - h / 2 := by linarith
  have hp : 0.88 ≤ h * (h + (1 - h / 2)) := by nlinarith
  have hw : W h (1 - h / 2) (4 / 5) ≤ 4 := by
    unfold W
    apply le_trans (b := 2.1 + 1.5)
    · apply add_le_add
      · rw [div_le_iff₀ hh]; linarith
      · rw [div_le_iff₀ (by positivity)]; linarith
    · norm_num
  have hm : Pmax h (1 - h / 2) (4 / 5) (1 / 2) ≤ 1 / 4 := by
    unfold Pmax
    rw [abs_of_pos (by norm_num : (0:ℝ) < 4 / 5), div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨le_rfl, by linarith, ?_, le_rfl, by linarith⟩
  have ht := mul_le_mul hm hw (show 0 ≤ W h (1 - h / 2) (4 / 5) by unfold W; positivity)
    (by norm_num)
  have he' : 2 * (1 / 2) * |(4 / 5 : ℝ)| / (h * (h + (1 - h / 2))) ≤ 1 := by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 4 / 5), div_le_iff₀ (by positivity)]
    linarith
  linarith

end RotationEnergyFrame
