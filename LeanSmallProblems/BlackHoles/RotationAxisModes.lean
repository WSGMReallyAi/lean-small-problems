module
public import LeanSmallProblems.BlackHoles.RotationAxisDamping

/-! # Two geodesic profiles and the saturation of axial energy -/
@[expose] public section
noncomputable section
namespace RotationAxisModes

theorem upper {u v f e δ : ℝ} (h : 2 - v = e * (2 - u) + f)
    (he : 0 < e) (hε : u ≤ 2 + δ) :
    f ≤ 2 - v + e * δ := by
  linarith only [h, mul_le_mul_of_nonneg_left hε he.le]

theorem lower {u v z e : ℝ} (h : u = e * v + z)
    (hv : 0 ≤ v) (he : 0 ≤ e) : z ≤ u := by
  linarith only [h, mul_nonneg he hv]

theorem angular {x y v : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    -(x ^ 2 * ((y * v) ^ 2 - (x * v) ^ 2) +
      x * y * (2 * (y * v) * (-x * v))) = v ^ 2 * x ^ 2 := by
  linarith only [congrArg (fun t : ℝ => t * (v ^ 2 * x ^ 2)) h]

theorem angular_speed {v s c : ℝ}
    (hv : 0 ≤ v) (h : s ^ 2 * c ^ 2 = 1) (h₁ : v = s * |c|) :
    v = 1 := by
  have h₂ : v ^ 2 = 1 := by rw [h₁, mul_pow, sq_abs, h]
  nlinarith

theorem parallel_speed {v : ℝ} (hv : 0 ≤ v) (h : -v ^ 2 = -1) :
    v = 1 := by nlinarith

theorem constant_mode {f h z : ℝ}
    (hf : h = 2 - f) (hz : h = z) (h₀ : f = 0 ∨ z = 0) :
    h = 2 ∨ h = 0 := by
  rcases h₀ with h₁|h₁
  · left; linarith
  right; linarith

theorem budget {n s y b k h : ℝ}
    (he : n + y = 2 * s + b - h) (hn : n ≤ k) :
    2 * s - y ≤ k + h - b := by
  linarith

end RotationAxisModes
