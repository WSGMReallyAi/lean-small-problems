module
public import LeanSmallProblems.BlackHoles.RotationLensTest

/-! # Reflection of Newton poles and the angular collar comparison -/
@[expose] public section
noncomputable section
namespace RotationScaleShell

/-- Outside distance minus the squared distance to an inside pole. -/
theorem mirror {r b : ℝ} (x : ℝ) (hr : r ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) :
    r ^ 2 + b ^ 2 - 2 * r * b * x ≤
      1 + b ^ 2 * r ^ 2 - 2 * r * b * x := by
  linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hb)]

theorem boundary (b x : ℝ) :
    1 ^ 2 + b ^ 2 - 2 * 1 * b * x = 1 + b ^ 2 * 1 ^ 2 - 2 * 1 * b * x := by
  ring

/-- Scale all electric and magnetic potentials by h and Y by h². -/
theorem twist (h dh u du v y dy : ℝ) :
    2 * h * dh * y + h ^ 2 * dy - 4 * (h * v) * (h * du + dh * u) =
    h ^ 2 * (dy - 4 * v * du) + 2 * h * dh * (y - 2 * v * u) := by
  ring

theorem collar {h : ℝ} (z t b : ℝ) (hh : h ^ 2 ≤ 1) :
    (h ^ 2 * z + h * b * t) ^ 2 ≤ 2 * z ^ 2 + 2 * b ^ 2 * t ^ 2 := by
  have h₄ : h ^ 4 ≤ 1 := by nlinarith [sq_nonneg h]
  linarith only [sq_nonneg (h ^ 2 * z - h * b * t),
    mul_le_mul_of_nonneg_right h₄ (sq_nonneg z),
    mul_le_mul_of_nonneg_right hh (sq_nonneg (b * t))]

theorem angular {δ x p : ℝ} (hd : 0 ≤ δ) (hx : x ^ 2 ≤ δ) (hp : p ^ 2 ≤ δ) :
    (δ + x * p) ^ 2 ≤ 4 * δ ^ 2 := by
  have hi := mul_le_mul hx hp (sq_nonneg p) hd
  linarith only [hi, sq_nonneg (δ - x * p)]

theorem replacement {a δ m e e' : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ δ)
    (hs : δ ≤ 1) (he : e ≤ e') (h : e' ≤ a * (δ + δ ^ 2))
    (ht : 2 * a * δ ≤ m) : e ≤ m := by
  have h₁ : δ ^ 2 ≤ δ := by nlinarith
  linarith only [ht, he, h, mul_le_mul_of_nonneg_left h₁ ha]

end RotationScaleShell
