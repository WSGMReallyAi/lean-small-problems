module
public import LeanSmallProblems.BlackHoles.RotationFlowComparison
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Comparison for axisymmetric maps on a ball centred on the interior rod -/
@[expose] public section
noncomputable section
namespace RotationRodDecay
open Real Set

theorem cosh_lower (t : ℝ) : 1 + t ^ 2 / 2 ≤ cosh t := by
  have h := self_le_sinh_iff.mpr (abs_nonneg (t / 2))
  rw [← abs_sinh] at h
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, sq_abs] at hh
  have H := cosh_two_mul (t / 2)
  rw [show 2 * (t / 2) = t by ring] at H
  nlinarith [cosh_sq_sub_sinh_sq (t / 2)]

theorem kernel (t : ℝ) : t ^ 2 / cosh t ^ 2 ≤ 1 / 2 := by
  rw [div_le_iff₀ (by positivity : 0 < cosh t ^ 2)]
  have h := pow_le_pow_left₀ (by positivity) (cosh_lower t) 2
  nlinarith [sq_nonneg (t ^ 2 - 2)]

/-- Radial and angular costs after the logarithmic polar coordinate is shrunk. -/
theorem cone (t d a : ℝ) (hd : 0 ≤ d) (ha : 0 ≤ a) :
    a * d + a * d * (t ^ 2 / cosh t ^ 2) / 4 ≤ (9 / 8) * a * d := by
  nlinarith [mul_le_mul_of_nonneg_left (kernel t) (mul_nonneg ha hd)]

theorem factor : (9 / 8 : ℝ) * (2 / 3) = 3 / 4 := by norm_num

/-- Numerator of the derivative of E(r)^3 / r^4. -/
theorem growth (E D r : ℝ) (hr : 0 < r) (h : E ≤ 3 / 4 * r * D) :
    0 ≤ 3 * E ^ 2 * D * r ^ 4 - E ^ 3 * (4 * r ^ 3) := by
  have h1 : 0 ≤ 3 * r * D - 4 * E := by linarith
  convert mul_nonneg (mul_nonneg (sq_nonneg E) (pow_nonneg hr.le 3)) h1 using 1
  ring

theorem decay {E : ℝ → ℝ} {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (h : MonotoneOn (fun t => E t ^ 3 / t ^ 4) (Ioi 0)) :
    (E s) ^ 3 * r ^ 4 ≤ (E r) ^ 3 * s ^ 4 := by
  have hr := hs.trans_le hsr
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mp (h hs hr hsr)

end RotationRodDecay
