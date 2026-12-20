module
public import LeanSmallProblems.BlackHoles.RotationMassArea

/-! # Rotation costs: arbitrary torus rank and a uniform four-dimensional bound -/
@[expose] public section
noncomputable section
namespace RotationSplitShift

/-- Integrated matrix identity after writing the angular potential as H f.
c represents the integrated mixed term before multiplication by two. -/
theorem transform {b u c h r w : ℝ}
    (hex : b = u + 2 * c + h) (hi : 2 * c = -h + w + 2 * r) :
    b = u + w + 2 * r := by linarith

theorem gap {b u r w δ : ℝ}
    (hb : b = u + w + 2 * r) (hg : δ * w ≤ u + 2 * r) : (1 + δ) * w ≤ b := by
  linarith

theorem shift {a b w z δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 < δ) (hg : (1 + δ) * w ≤ b) (hz : z ^ 2 ≤ 4 * a * w) :
    |z| ≤ (a + b) / √(1 + δ) := by
  have hp : 0 < 1 + δ := by linarith
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hp)]
  have hs : (|z| * √(1 + δ)) ^ 2 ≤ (a + b) ^ 2 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt hp.le]
    nlinarith only [mul_le_mul_of_nonneg_right hz hp.le,
      mul_le_mul_of_nonneg_left hg ha, sq_nonneg (a - b)]
  nlinarith only [hs, add_nonneg ha hb, mul_nonneg (abs_nonneg z) (Real.sqrt_nonneg (1 + δ))]

/-- Two-dimensional base: the twist pairing is bounded by the geometric
mean of the ordinary gradient and the full twist potential. -/
theorem surface {g w r b z : ℝ} (hg : 0 ≤ g) (hw : 0 ≤ w) (hr : 0 ≤ r)
    (hb : b = g + w / 2 + r) (hz : z ^ 2 ≤ g * w) :
    |z| ≤ b / √2 := by
  have h : 2 * z ^ 2 ≤ b ^ 2 := by
    rw [hb]
    nlinarith [sq_nonneg (g - w / 2), mul_nonneg hg hr, mul_nonneg hw hr, sq_nonneg r]
  rw [le_div_iff₀ (by positivity : (0:ℝ) < √2)]
  have hs : (|z| * √2) ^ 2 ≤ b ^ 2 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  nlinarith only [hs, show 0 ≤ b by linarith,
    mul_nonneg (abs_nonneg z) (Real.sqrt_nonneg 2)]

theorem bound {g w r b z : ℝ} (hg : 0 ≤ g) (hw : 0 ≤ w) (hr : 0 ≤ r)
    (hb : b = g + w / 2 + r) (hz : z ^ 2 ≤ g * w) :
    (1 - 1 / √2) * b ≤ b + z ∧ b + z ≤ (1 + 1 / √2) * b := by
  have h := abs_le.mp (surface hg hw hr hb hz)
  constructor <;> linarith [show b / √2 = 1 / √2 * b by ring]

theorem boost_speed {r a Δ t : ℝ} (hr : 0 < r) (h : Δ ≤ r ^ 2)
    (hd : 0 ≤ Δ) (ht : t ≤ 1) : a ^ 2 * Δ * t / (r ^ 2 + a ^ 2) ^ 2 ≤ 1 / 4 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg (sq_nonneg a) hd),
    mul_le_mul_of_nonneg_left h (sq_nonneg a), sq_nonneg (r ^ 2 - a ^ 2)]

theorem boost_factor {v : ℝ} (hv : v ≤ 1 / 4) :
    (1 + v) / (1 - v) ≤ 5 / 3 := by
  rw [div_le_iff₀ (by linarith : 0 < 1 - v)]
  linarith

theorem hardy_factor {c a v b : ℝ} (hc : c ≤ (20 / 3) * v)
    (hv : v ≤ 4 * b) (hb : b ≤ a) : c ≤ (80 / 3) * a := by
  linarith

end RotationSplitShift
