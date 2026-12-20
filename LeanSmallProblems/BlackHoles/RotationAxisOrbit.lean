module
public import LeanSmallProblems.BlackHoles.RotationScaleRate

/-! # The corrected logarithmic orbit radius and the dilation flux -/
@[expose] public section
noncomputable section
namespace RotationAxisOrbit

theorem corrected {d d' m n a' b : ℝ} (h : d' = 2 * m - 2 * n)
    (ha : a' = m / 2 - 1) (hb : d' = d - n - b) :
    let f := n - 2 * m + 2
    a' + d' / 4 = -f / 2 ∧ b = d + f - 2 := by
  dsimp
  constructor <;> linarith

theorem speed {m n : ℝ} (hn : m ^ 2 ≤ 2 * n) :
    2 * (m / 2 - 1) ^ 2 ≤ n - 2 * m + 2 := by
  linarith

theorem dilate (x y dx w dy s ds : ℝ) :
    (2 * s * dy + 2 * ds * w) - 4 * (s * y * dx + y * (s * dx + ds * x)) =
    2 * s * (dy - 4 * y * dx) + 2 * ds * (w - 2 * x * y) := by
  ring

theorem pair {d e r z v : ℝ} (h : r ^ 2 ≤ d * e) (he : 0 ≤ e) (hd : 0 ≤ d) :
    (r + 2 * z * v) ^ 2 ≤ (d + 4 * z ^ 2) * (e + v ^ 2) := by
  rcases hd.eq_or_lt with h₀|h₀
  · rw [← h₀, zero_mul] at h
    have hr : r = 0 := by nlinarith
    rw [← h₀, hr]
    linarith only [mul_nonneg (sq_nonneg z) he]
  apply le_of_mul_le_mul_left _ h₀
  linarith only [sq_nonneg (d * v - 2 * z * r),
    mul_le_mul_of_nonneg_left h hd, mul_le_mul_of_nonneg_left h (sq_nonneg z)]

theorem flux_gap {m f b : ℝ} (hb : 1 ≤ b)
    (hs : (m - 2) ^ 2 ≤ 2 * f) (hm : m ^ 2 ≤ b * f) : 1 / 2 ≤ b * f := by
  have hf : 0 ≤ f := by nlinarith
  by_contra! h
  have h₁ : m < 1 := by nlinarith
  nlinarith

theorem weighted {p a d f k c : ℝ} (hp : p = a + d / 4)
    (hg : c ≤ Real.exp (k * d) * f) :
    c * Real.exp (4 * k * a) ≤ Real.exp (4 * k * p) * f := by
  have h := mul_le_mul_of_nonneg_left hg (Real.exp_pos (4 * k * a)).le
  rw [← mul_assoc, ← Real.exp_add, mul_comm (Real.exp (4 * k * a)),
    show 4 * k * a + k * d = 4 * k * p by rw [hp]; ring] at h
  exact h

end RotationAxisOrbit
