module
public import LeanSmallProblems.BlackHoles.RotationFloorReset

/-! # The common clock and the relative excess of an upper shot
See notes/rotation-chord.md for the radial hypotheses and analytic steps.
-/
@[expose] public section
noncomputable section
namespace RotationFloorClock
open Set Real Finset

theorem excess {v : ℝ} :
    1 - 2 * v / (1 + v ^ 2) = (v - 1) ^ 2 / (1 + v ^ 2) := by
  field_simp
  ring

/-- a = U y / (2B), derivatives in the clock variable. -/
theorem filterODE {U y B α : ℝ} (hb : 0 < B) (h : 0 < U) :
    (((-(1 - α) * U) * y + U * (2 * B * α / U)) * (2 * B) -
      U * y * (2 * (α * B))) / (2 * B) ^ 2 = α - U * y / (2 * B) := by
  field_simp
  ring

/-- Relative excess z and speed ratio r. -/
theorem distortion {z r v : ℝ} (hz : 0 < z) (hv : 0 < v) (hr : 0 ≤ r)
    (eq : v ^ 2 * (1 - r ^ 2) = z * (2 + z)) :
    (v ^ 2 / (1 + v ^ 2) * (z + 1 - r)) / z - 1 =
      (z + 1 - r) / ((1 + v ^ 2) * (1 + r)) := by
  field_simp
  linarith

theorem good {z r v : ℝ} (hz : 0 ≤ z) (hr : 0 ≤ r) (ur : r ≤ 1)
    (hv : 99 / 100 ≤ v ^ 2) :
    (z + 1 - r) / ((1 + v ^ 2) * (1 + r)) ≤
      51 / 50 * (v ^ 2 / (1 + v ^ 2) * (z + 1 - r)) := by
  have h : 1 ≤ 51 / 50 * v ^ 2 * (1 + r) := by nlinarith
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ z + 1 - r by linarith)]

theorem small {z r v : ℝ} (hz : 0 ≤ z) (uz : z ≤ 1 / 4) (hr : 0 ≤ r) (ur : r ≤ 1)
    (hv : 99 / 100 ≤ v ^ 2) (eq : v ^ 2 * (1 - r ^ 2) = z * (2 + z)) :
    (z + 1 - r) / ((1 + v ^ 2) * (1 + r)) ≤
      13 / 20 * (v ^ 2 / (1 + v ^ 2) * (z + 1 - r)) := by
  have l : 3 / 5 ≤ r := by
    have aux := mul_le_mul_of_nonneg_right hv (show 0 ≤ 1 - r ^ 2 by nlinarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr uz) (show 0 ≤ 2 + z by linarith)]
  have h : 1 ≤ 13 / 20 * v ^ 2 * (1 + r) := by nlinarith
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ z + 1 - r by linarith)]

theorem allSpeeds {z r v : ℝ} (hz : 0 ≤ z) (uz : z ≤ 1) (hr : 0 ≤ r) (ur : r ≤ 1)
    (hv : 0 < v) (eq : v ^ 2 * (1 - r ^ 2) = z * (2 + z)) :
    (z + 1 - r) / ((1 + v ^ 2) * (1 + r)) ≤ 3 * z / v ^ 2 := by
  have l : v ^ 2 * (1 - r) ≤ 3 * z := by
    nlinarith [mul_le_mul_of_nonneg_left (show r ^ 2 ≤ r by nlinarith) (sq_nonneg v)]
  refine le_trans (b := (z + 1 - r) / (1 + v ^ 2)) ?_ ?_
  · exact div_le_div_of_nonneg_left (by linarith) (by positivity)
      (by nlinarith [mul_nonneg (sq_nonneg v) hr])
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hz (sq_nonneg v)]

end RotationFloorClock
