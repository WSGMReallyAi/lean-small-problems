module
public import LeanSmallProblems.BlackHoles.RotationAxisCalibrate
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Mean direction and transverse spread of finitely many weights -/
@[expose] public section
noncomputable section
namespace RotationAxisSpread
open scoped RealInnerProductSpace

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def moment (r : ι → ℝ) (a : ι → V) (v : V) := ∑ i, r i * ⟪a i, v⟫ ^ 2

theorem split {r : ι → ℝ} {a : ι → V} {m : V} (hs : ∑ i, r i = 1)
    (ha : ∑ i, r i • a i = m) (v : V) :
    moment r a v = ⟪m, v⟫ ^ 2 + moment r (fun i => a i - m) v := by
  have h : ∑ i, r i * ⟪a i, v⟫ = ⟪m, v⟫ := by
    rw [← ha, sum_inner]
    simp only [real_inner_smul_left]
  simp only [moment, inner_sub_left]
  rw [RotationAxisCalibrate.variance r (fun i => ⟪a i, v⟫) _ hs h]
  ring

theorem criterion {r : ι → ℝ} {a : ι → V} {m : V} (hs : ∑ i, r i = 1)
    (ha : ∑ i, r i • a i = m) (hm : m ≠ 0)
    (hb : ∀ i, ⟪a i, m⟫ = ‖m‖ ^ 2) :
    (∀ v, moment r a v ≤ ‖m‖ ^ 2 * ‖v‖ ^ 2) ↔
    (∀ v, moment r (fun i => a i - m) v ≤ ‖m‖ ^ 2 * ‖v‖ ^ 2) := by
  constructor
  · intro h v
    linarith [split hs ha v, h v, sq_nonneg ⟪m, v⟫]
  intro h v
  let c := ⟪m, v⟫ / ‖m‖ ^ 2
  have hc : c * ‖m‖ ^ 2 = ⟪m, v⟫ :=
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hm))
  have he : moment r (fun i => a i - m) (v - c • m) =
      moment r (fun i => a i - m) v := by
    simp only [moment, inner_sub_right, real_inner_smul_right,
      inner_sub_left, hb, real_inner_self_eq_norm_sq, sub_self, sub_zero]
  have hn : ‖m‖ ^ 2 * ‖v - c • m‖ ^ 2 = ‖m‖ ^ 2 * ‖v‖ ^ 2 - ⟪m, v⟫ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm m v,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    linear_combination (c * ‖m‖ ^ 2 - ⟪m, v⟫) * hc
  have H := h (v - c • m)
  rw [he, hn] at H
  linarith [split hs ha v]

theorem opposite (b v : V) :
    (⟪b, v⟫ ^ 2 + ⟪-b, v⟫ ^ 2) / 2 = ⟪b, v⟫ ^ 2 := by
  rw [inner_neg_left]
  ring

theorem pair_iff (b : V) (w : ℝ) :
    (∀ v, (⟪b, v⟫ ^ 2 + ⟪-b, v⟫ ^ 2) / 2 ≤ w ^ 2 * ‖v‖ ^ 2) ↔ ‖b‖ ^ 2 ≤ w ^ 2 := by
  simp only [opposite]
  constructor
  · intro h
    by_cases hb : b = 0
    · simp [hb, sq_nonneg]
    have H := h b
    rw [real_inner_self_eq_norm_sq, sq (‖b‖ ^ 2)] at H
    exact le_of_mul_le_mul_right H (sq_pos_of_pos (norm_pos_iff.mpr hb))
  intro h v
  calc
    _ ≤ (‖b‖ * ‖v‖) ^ 2 := by
      rw [← sq_abs ⟪b, v⟫]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm b v) _
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

end RotationAxisSpread
