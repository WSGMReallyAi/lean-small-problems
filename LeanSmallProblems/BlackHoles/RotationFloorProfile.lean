module
public import LeanSmallProblems.BlackHoles.RotationFloorReset

/-! # The critical reset constant and the speed defect
See notes/rotation-chord.md for the radial hypotheses and analytic steps.
-/
@[expose] public section
noncomputable section
namespace RotationFloorProfile
open Set Real Finset

/-- beta = 1-alpha has the same squared deviation. -/
theorem control (v : ℝ) :
    (1 / (1 + v ^ 2) - 1 / 2) ^ 2 ≤ (v - 1) ^ 2 / (2 * (1 + v ^ 2)) := by
  field_simp
  nlinarith [sq_nonneg ((v - 1) ^ 2)]

theorem filterEnergy (a α : ℝ) :
    2 * (a - 1 / 2) * (α - a) + (a - 1 / 2) ^ 2 ≤ (α - 1 / 2) ^ 2 := by
  nlinarith [sq_nonneg (a - α)]

theorem outside {v : ℝ} (pv : 0 ≤ v) (sm : v ^ 2 ≤ 99 / 100) :
    1 / 80000 ≤ (v - 1) ^ 2 / (1 + v ^ 2) := by
  have k : v ≤ 199 / 200 := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- a is evaluated at the *actual* limiting area cut. E = exp(2 I),
where I is the integrated departure of beta from one half. -/
theorem sharp {x a d E t : ℝ} (pa : 0 < a) (pe : 0 ≤ E)
    (ue : E ≤ 128 / 125) (pt : 0 < t)
    (radius : t = a ^ 2 * (1 + d) ^ 2 * E)
    (reset : x / t ≤ (1 - a) / (2 * a)) :
    x ≤ 16 / 125 * (1 + d) ^ 2 := by
  have k : a * (1 - a) * E ≤ 32 / 125 := by
    nlinarith [mul_nonneg (sq_nonneg (a - 1 / 2)) pe]
  rw [div_le_div_iff₀ pt (by positivity), radius] at reset
  apply le_of_mul_le_mul_left _ pa
  nlinarith only [reset, mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left k (sq_nonneg (1 + d))) pa.le]

theorem recordSpeed {s t : ℝ} (ps : 0 < s) (hs : s < 1)
    (h : t ≤ s) :
    2 * t / (1 + t ^ 2) ≤ 2 * s / (1 + s ^ 2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1 - s * t by nlinarith)]

end RotationFloorProfile
