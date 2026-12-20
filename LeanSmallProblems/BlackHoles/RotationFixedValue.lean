module
public import LeanSmallProblems.BlackHoles.RotationRangeMass

/-! # Initial momenta and the optical value at fixed couplings -/
@[expose] public section
noncomputable section
namespace RotationFixedValue
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem flat_energy {t V : ℝ} {u : E} (he : t ^ 2 + ‖u‖ ^ 2 = 4 * V) :
    (t ^ 2 + ‖u‖ ^ 2) / 4 + V = 2 * V := by linarith

theorem eikonal {m v : ℝ} {u : E} (he : m ^ 2 + ‖u‖ ^ 2 = 4 * v) :
    m ^ 2 + 4 * ‖(-1 / 2 : ℝ) • u‖ ^ 2 = 4 * v := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linarith

theorem defect {m v : ℝ} {u b : E} (hu : m ^ 2 + 4 * ‖u‖ ^ 2 = 4 * v)
    (hb : m ^ 2 + 4 * ‖b‖ ^ 2 = 4 * v) (s : ℝ) :
    4 * v - (m ^ 2 + 4 * ‖s • u + (1 - s) • b‖ ^ 2) =
      4 * s * (1 - s) * ‖u - b‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  linear_combination -s * hu - (1 - s) * hb

theorem strict {m v : ℝ} {u b : E} (hu : m ^ 2 + 4 * ‖u‖ ^ 2 = 4 * v)
    (hb : m ^ 2 + 4 * ‖b‖ ^ 2 = 4 * v) (hne : u ≠ b)
    {s : ℝ} (hs : 0 < s) (hl : s < 1) :
    m ^ 2 + 4 * ‖s • u + (1 - s) • b‖ ^ 2 < 4 * v := by
  apply sub_pos.mp
  rw [defect hu hb]
  have hg := sub_pos.mpr hl
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  positivity

theorem residual (u b : E) :
    ‖u‖ ^ 2 / 4 + ‖b‖ ^ 2 + ⟪u,b⟫ = ‖(1/2 : ℝ) • u + b‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

omit [InnerProductSpace ℝ E] in
theorem horizon_bound {m H C : ℝ} {p : E} (hH : 0 < H) (hm : 2 * H ≤ m)
    (he : m ^ 2 + ‖p‖ ^ 2 = C ^ 2) (hc : 0 ≤ C) :
    2 * H ≤ C ∧ (m = C ↔ p = 0) := by
  constructor
  · nlinarith [sq_nonneg ‖p‖]
  constructor
  · intro h
    rw [h] at he
    exact norm_eq_zero.mp (by nlinarith)
  · intro h
    rw [h,norm_zero] at he
    nlinarith

end RotationFixedValue
