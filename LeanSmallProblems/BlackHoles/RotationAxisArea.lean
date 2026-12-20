module
public import LeanSmallProblems.BlackHoles.RotationAxisSpread

/-! # Concentrating a signed loop area on one Maxwell label -/
@[expose] public section
noncomputable section
namespace RotationAxisArea

variable {ι : Type*} [Fintype ι]

theorem carrier (a e : ι → ℝ) (he : ∀ i, 0 ≤ e i) (ha : ∑ i, a i ≠ 0) :
    ∃ i, a i ≠ 0 ∧ |∑ j, a j| * e i ≤ |a i| * ∑ j, e j := by
  have hpos : 0 < |∑ i, a i| := abs_pos.mpr ha
  obtain ⟨k, hk⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    simp [h] at ha
  by_contra! h
  have hs : ∑ i, |a i| * (∑ j, e j) < ∑ i, |∑ j, a j| * e i := by
    apply Finset.sum_lt_sum
    · intro i _
      by_cases hi : a i = 0
      · rw [hi, abs_zero, zero_mul]
        exact mul_nonneg hpos.le (he i)
      exact (h i hi).le
    exact ⟨k, Finset.mem_univ k, h k hk⟩
  rw [← Finset.sum_mul, ← Finset.mul_sum] at hs
  exact hs.not_ge (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
    (Finset.sum_nonneg (fun i _ => he i)))

theorem scale {a A e E : ℝ} (ha : a ≠ 0) (h : |A| * e ≤ |a| * E) :
    ∃ x y : ℝ, x * y * a = A ∧ x ^ 2 = y ^ 2 ∧ x ^ 2 * e ≤ E := by
  let z := A / a
  have he : |z| * e ≤ E := by
    dsimp [z]
    rw [abs_div, div_mul_eq_mul_div, div_le_iff₀ (abs_pos.mpr ha)]
    linarith
  have hx := Real.sq_sqrt (abs_nonneg z)
  have hz : z * a = A := div_mul_cancel₀ _ ha
  rcases le_total 0 z with hp | hn
  · refine ⟨√|z|, √|z|, ?_, rfl, by rwa [hx]⟩
    rw [← sq, hx, abs_of_nonneg hp, hz]
  · refine ⟨√|z|, -√|z|, ?_, by ring, by rwa [hx]⟩
    rw [mul_neg, ← sq, hx, abs_of_nonpos hn, neg_neg, hz]

theorem concentrate (a e : ι → ℝ) (he : ∀ i, 0 ≤ e i) (ha : ∑ i, a i ≠ 0) :
    ∃ i, ∃ x y : ℝ, x * y * a i = ∑ j, a j ∧ x ^ 2 = y ^ 2 ∧
        x ^ 2 * e i ≤ ∑ j, e j := by
  obtain ⟨i, hi, hc⟩ := carrier a e he ha
  exact ⟨i, scale hi hc⟩

theorem keep_center (d old new : ℝ) :
    (d + 4 * (new - old)) - 4 * new = d - 4 * old := by ring

theorem rectangle (d : ℝ) : 4 * ((-d / 4) * (-1)) = d := by ring

end RotationAxisArea
