module
public import LeanSmallProblems.BlackHoles.RotationRangeMode

/-! # A covariant packet and the finite-time energy estimate -/
@[expose] public section
noncomputable section
namespace RotationFixedWave

theorem positive_weight {c w : ℝ} (hw : w ≤ c ^ 2) : c ^ 2 ≤ 2 * c ^ 2 - w := by
  linarith

theorem principal {c s w : ℝ} (hc : 0 < c) (hs : 0 < s) (hw : w ≤ c ^ 2) (p q : ℝ) :
    4 * s ^ 2 * c ^ 2 * p * q ≤
    2 * s * c * (p ^ 2 + s ^ 2 * (2 * c ^ 2 - w) * q ^ 2) := by
  have h : 0 ≤ s ^ 2 * (c ^ 2 - w) * q ^ 2 :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hw)) (sq_nonneg _)
  have h₁ := mul_nonneg (show 0 ≤ 2 * s * c by positivity)
    (add_nonneg (sq_nonneg (p - s * c * q)) h)
  linarith

theorem shear (x y b : ℝ) (hb : 0 ≤ b) : 2 * b * x * y ≤ b * (x ^ 2 + y ^ 2) := by
  linarith [mul_nonneg hb (sq_nonneg (x - y))]

theorem envelope (s c : ℝ) (t g b : ℝ) :
    HasDerivAt (fun x => Real.exp (-(x * g + x ^ 3 * b / 3) / (2 * s * c)))
      (Real.exp (-(t * g + t ^ 3 * b / 3) / (2 * s * c)) *
        (-(g + t ^ 2 * b) / (2 * s * c))) t := by
  have h := hasDerivAt_id' t
  convert ((((h.mul_const g).add (((h.pow 3).mul_const b).div_const 3)).neg.div_const
    (2 * s * c)).exp) using 1
  norm_num
  ring

theorem cancel {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (t g b : ℝ) :
    2 * s * c * (-(g + t ^ 2 * b) / (2 * s * c)) + g + t ^ 2 * b = 0 := by
  field_simp
  ring

theorem lower {E : Type*} [NormedAddCommGroup E] {u v : E} {A B : ℝ}
    (ha : A ≤ ‖u‖) (hb : ‖v - u‖ ≤ B) : A - B ≤ ‖v‖ := by
  linarith [norm_sub_norm_le u v, norm_sub_rev v u]

end RotationFixedWave
