module
public import LeanSmallProblems.BlackHoles.RotationSeedCubic

/-! # Error in normalized electrostatic work fractions
The approximations may have the wrong sign, including on inactive rows.
Clipping before normalization preserves the error bound in the original scale.
-/
@[expose] public section
noncomputable section
namespace RotationWorkError

variable {ι : Type*} [Fintype ι]

/-- An absolute error bound for the work vector gives a nonzero clipped
denominator and an ℓ¹ error bound for the probability vector. -/
theorem normalize {d f : ι → ℝ} {L E : ℝ}
    (hd : ∀ i, 0 ≤ d i) (hL : 0 < L) (hmass : L ≤ ∑ i, d i)
    (herr : (∑ i, |f i - d i|) ≤ E) (hsmall : E < L) :
    0 < (∑ i, max (f i) 0) ∧
    (∑ i, |max (f i) 0 / (∑ j, max (f j) 0) - d i / (∑ j, d j)|) ≤ 2 * E / L := by
  let g (i : ι) := max (f i) 0
  let A := ∑ i, g i
  let D := ∑ i, d i
  have hg : ∀ i, 0 ≤ g i := fun i => le_max_right _ _
  have hclip : (∑ i, |g i - d i|) ≤ E := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) herr
    rcases le_total (f i) 0 with hf | hf
    · have h := hd i
      unfold g
      rw [max_eq_right hf, abs_of_nonpos (by linarith : 0 - d i ≤ 0),
        abs_of_nonpos (by linarith : f i - d i ≤ 0)]
      linarith
    · unfold g
      rw [max_eq_left hf]
  have hsum : |D - A| ≤ E := by
    unfold D A
    rw [abs_sub_comm, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans hclip
  have hA : 0 < A := by
    have h := (abs_le.mp hsum).2
    change L ≤ D at hmass
    linarith
  have hD : 0 < D := hL.trans_le hmass
  have hunit : (∑ i, g i / A) = 1 := by
    rw [← Finset.sum_div]
    exact div_self hA.ne'
  have hterm (i : ι) :
      |g i / A - d i / D| * D ≤ |g i - d i| + |D - A| * (g i / A) := by
    have he : (g i / A - d i / D) * D = (g i - d i) + (D - A) * (g i / A) := by
      field_simp
      ring
    calc
      _ = |(g i / A - d i / D) * D| := by rw [abs_mul, abs_of_pos hD]
      _ ≤ _ := by
        rw [he]
        apply (abs_add_le _ _).trans
        rw [abs_mul, abs_of_nonneg (div_nonneg (hg i) hA.le)]
  refine ⟨hA, (le_div_iff₀ hL).mpr ?_⟩
  change (∑ i, |g i / A - d i / D|) * L ≤ 2 * E
  refine le_trans (mul_le_mul_of_nonneg_left hmass
    (Finset.sum_nonneg fun i _ => abs_nonneg (g i / A - d i / D))) ?_
  rw [Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun i _ => hterm i) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hunit, mul_one]
  linarith only [hclip, hsum]

end RotationWorkError
