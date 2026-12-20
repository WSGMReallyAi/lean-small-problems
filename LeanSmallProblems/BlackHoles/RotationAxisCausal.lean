module
public import LeanSmallProblems.BlackHoles.RotationRodBalance

/-! # Radial estimates for the reconstructed stationary metric -/
@[expose] public section
noncomputable section
namespace RotationAxisCausal

theorem speed {D L C a r B : ℝ} (hd : 0 < D) (hl : 0 < L)
    (ha : 0 ≤ a) (hb : 0 ≤ B)
    (hg : -(D / L) * a ^ 2 + C ^ 2 / L * (r ^ 2 / D) + B ≤ 0) :
    C * |r| ≤ D * a := by
  have h : -(D / L) * a ^ 2 + C ^ 2 / L * (r ^ 2 / D) ≤ 0 := by linarith
  field_simp at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_abs, mul_pow]
  linarith

theorem escape {D L C : ℝ} (hd : 0 < D) (hl : 0 < L) (hc : 0 < C)
    {e : ℝ} (he : 0 < e) :
    -(D / L) * (C / D + e) ^ 2 + C ^ 2 / (L * D) < 0 := by
  field_simp
  nlinarith [show 0 < D * C * e by positivity, show 0 < D ^ 2 * e ^ 2 by positivity]

/-- Regular advanced coordinate v = τ + log(r-h)/(2κ). -/
theorem advanced {r l L κ : ℝ} (hr : 0 < r) (hl : 0 < l) (hL : 0 < L)
    (hk : 0 < κ) (C v b : ℝ) :
    -(r * l / L) * (v - b / (2 * κ * l)) ^ 2 + C ^ 2 / (L * r * l) * b ^ 2 =
    -(r * l / L) * v ^ 2 + r / (κ * L) * v * b +
      (C ^ 2 / r - r / (4 * κ ^ 2)) / (L * l) * b ^ 2 := by
  field_simp
  ring

/-- Retarded coordinate with angular-dependent radial derivative C/Δ. -/
theorem retarded {D L z : ℝ} (hd : 0 < D) (hl : 0 < L) (hx : 0 < z)
    (C v b : ℝ) :
    z ^ 2 * (-(D / L) * (v - C / (D * z ^ 2) * b) ^ 2 +
      C ^ 2 / (L * D) * (b / z ^ 2) ^ 2) =
    -(z ^ 2 * D / L) * v ^ 2 + 2 * (C / L) * v * b := by
  field_simp
  ring

theorem angular_shift {B : ℝ} (hb : 0 < B) (a y z : ℝ) :
    B * (y - a / B * z) ^ 2 + 2 * a * (y - a / B * z) * z =
      B * y ^ 2 - (a ^ 2 / B) * z ^ 2 := by
  field_simp
  ring

end RotationAxisCausal
