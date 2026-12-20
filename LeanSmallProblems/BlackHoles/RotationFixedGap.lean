module
public import LeanSmallProblems.BlackHoles.RotationRangeMass

/-! # A sharp semiconvexity bound for the radial action -/
@[expose] public section
noncomputable section
namespace RotationFixedGap
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem support {V d b r : ℝ} (hV : 0 ≤ V) (h : d - r / 16 ≤ b) :
    V * d - V * r / 16 ≤ V * Real.exp b - V := by
  have he := Real.add_one_le_exp b
  linarith [mul_le_mul_of_nonneg_left (show d - r / 16 + 1 ≤ Real.exp b by linarith) hV]

theorem riccati {t h V s : ℝ} (he : t ^ 2 + s = h ^ 2 + 4 * V) :
    V / 4 - ((t - h) / 4) ^ 2 = (s + 2 * h * (t - h)) / 16 := by
  linarith

theorem gap {t h V s : ℝ} (he : t ^ 2 + s = h ^ 2 + 4 * V) (u v : E) :
    ‖v‖ ^ 2 - V / 4 * ‖u‖ ^ 2 =
      ‖v - ((t - h) / 4) • u‖ ^ 2 +
      (-V / 2 * ‖u‖ ^ 2 + (t - h) / 2 * ⟪v,u⟫) +
      (s + 2 * h * (t - h)) / 16 * ‖u‖ ^ 2 := by
  rw [← riccati he, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

theorem boundary {u : ℝ → E} {v : E} {t : ℝ → ℝ} {y V h : ℝ}
    (ht : HasDerivAt t (-2 * V) y) (hu : HasDerivAt u v y) :
    HasDerivAt (fun x => (t x - h) / 4 * ‖u x‖ ^ 2)
      (-V / 2 * ‖u y‖ ^ 2 + (t y - h) / 2 * ⟪v,u y⟫) y := by
  convert ((ht.sub_const h).div_const 4).mul hu.norm_sq using 1
  simp only [real_inner_comm v (u y)]
  ring

theorem comparison {t h V s : ℝ} (hh : 0 ≤ h) (ht : h ≤ t) (hs : 0 ≤ s)
    (he : t ^ 2 + s = h ^ 2 + 4 * V) (u v : E) :
    ‖v - ((t - h) / 4) • u‖ ^ 2 +
      (-V / 2 * ‖u‖ ^ 2 + (t - h) / 2 * ⟪v,u⟫) ≤ ‖v‖ ^ 2 - V / 4 * ‖u‖ ^ 2 := by
  rw [gap he u v]
  have h₁ := sub_nonneg.mpr ht
  exact le_add_of_nonneg_right (by positivity)

theorem sharp {κ : ℝ} (hk : 1 / 8 < κ) :
    ∃ r : ℝ, 0 < r ∧ (1 / 4 + r) - 2 * κ < 0 := by
  exact ⟨κ - 1/8, by linarith, by linarith⟩

theorem jacobi {M h d I : ℝ} (hm : 0 < M) (hh : 0 < h) (hi : 0 ≤ I)
    (he : 2 * d / h - 2 / M = I) : h / M ≤ d := by
  rw [div_le_iff₀ hm]
  field_simp at he
  nlinarith [mul_nonneg (mul_nonneg hm.le hh.le) hi]

end RotationFixedGap
