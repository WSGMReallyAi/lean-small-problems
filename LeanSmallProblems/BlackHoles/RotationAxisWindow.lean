module
public import LeanSmallProblems.BlackHoles.RotationScaleRate

/-! # From a ball estimate to a fixed annular window -/
@[expose] public section
noncomputable section
namespace RotationAxisWindow

theorem tail {s t mass : ℝ} (hs : 0 < s) (ht : 2 * s ≤ t)
    (hm : 0 ≤ mass) :
    s * mass / t ^ 2 ≤ mass / (4 * s) := by
  have hp : 0 < t := by linarith
  field_simp
  have h₁ : 4 * s ^ 2 ≤ t ^ 2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left h₁ hm]

theorem reduce {b h m δ l : ℝ} (hl : 0 < l)
    (ha : h ≤ 1) (hs : 16 * l ≤ δ / 2)
    (hu : b ≤ l * h + m / l + m / (4 * l) + 15 * l)
    (hb : δ ≤ b) : δ * l / 3 ≤ m := by
  have hs' : δ / 2 ≤ m / l + m / (4 * l) := by
    linarith only [hu, hb, hs, mul_le_mul_of_nonneg_left ha hl.le]
  have hd : 0 < δ := by linarith
  field_simp at hs'
  linarith only [hs', mul_pos hd hl]

theorem annulus {b s m m' c : ℝ} (hb : b = m - s * m')
    (hs : 0 ≤ s) (hm : c ≤ m) (hm' : m' ≤ 7) (hl : 14 * s ≤ c) :
    c / 2 ≤ b := by
  linarith only [hb, hm, hl, mul_le_mul_of_nonneg_left hm' hs]

theorem vertical {w h d d' a m b : ℝ}
    (hd : 0 ≤ d') (ha : a ≤ w * h) (hm : b ≤ m)
    (hb : m = d / 2 + a - d' / 2) : b ≤ d / 2 + w * h := by
  linarith

theorem ray_gap {a a₀ j c b e t : ℝ}
    (he : |a - a₀| ≤ e) (hj : c * t ≤ j) (ha : a₀ = b + j / 2) :
    b + c * t / 2 - e ≤ a := by
  linarith only [(abs_le.mp he).1, hj, ha]

end RotationAxisWindow
