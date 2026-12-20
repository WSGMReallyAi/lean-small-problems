module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Bounds in the reduction to one scalar amplitude -/
@[expose] public section
noncomputable section
namespace RotationCubic

/-- Absorb the scalar mass using the positive compression. -/
theorem coercive {H E A m : ℝ} (h : 0 ≤ H) (he : 0 ≤ E)
    (hm : m ≤ 4 * H) (hb : 0.99 * E + 0.1 * A - 140 * m ≤ H) :
    E + A ≤ 6000 * H := by linarith

/-- First use the old enclosure to ensure nonzero overlap, then pair
the residual with the exact kernel and feed the estimate back. -/
theorem refine_mode {e d : ℝ} (he : 0 ≤ e) (hd : 0 ≤ d)
    (h₀ : d ≤ 4 / 10 ^ 6)
    (h₁ : e ^ 2 ≤ 6000 * (1 / 10 ^ 16 + d) * e)
    (h₂ : d * (0.54 - e) ≤ (2 + e) / 10 ^ 16) :
    d ≤ 5 / 10 ^ 16 ∧ e ≤ 4 / 10 ^ 12 := by
  have h : e ≤ 6000 * (1 / 10 ^ 16 + d) := by
    by_cases h : e = 0
    · linarith
    exact le_of_mul_le_mul_right (by rw [← sq]; exact h₁) (lt_of_le_of_ne he (Ne.symm h))
  have h' : e ≤ 0.025 := by linarith
  have hh : d ≤ 5 / 10 ^ 16 := by linarith [mul_le_mul_of_nonneg_left h' hd]
  exact ⟨hh, by linarith⟩

theorem weighted {b v r : ℝ} (hb : 0 ≤ b) (hv : 0 ≤ v) (_hr : 0 ≤ r)
    (vmax : v ≤ 2 / 10 ^ 11) (rmax : r ≤ 1 / 10 ^ 13)
    (h : b ^ 2 ≤ (40 * v ^ 2 + 8 * r * v) * b) : 2 * b ≤ 1 / 10 ^ 18 := by
  have hx : 40 * v ^ 2 + 8 * r * v ≤ 1 / (2 * 10 ^ 18) := by
    nlinarith [mul_le_mul rmax vmax hv (by norm_num)]
  by_contra! hc
  nlinarith [mul_le_mul_of_nonneg_right hx hb]

open scoped RealInnerProductSpace
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The missing energy after substituting any approximate solution of
the positive block is exactly a squared dual residual. -/
theorem remainder (L : X →ₗ[ℝ] ℝ) (b w : X) (c : ℝ)
    (hw : ∀ x, ⟪w, x⟫ + L x = 0) :
    (⟪b, b⟫ + 2 * L b + c) - (⟪w, w⟫ + 2 * L w + c) = ‖b - w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_comm w b]
  linarith [hw w, hw b]

theorem dual (L : X →ₗ[ℝ] ℝ) (b w : X) (r : ℝ) (hr : 0 ≤ r)
    (hw : ∀ x, ⟪w, x⟫ + L x = 0)
    (hb : ∀ x, ⟪b, x⟫ + L x ≤ r * ‖x‖) : ‖b - w‖ ≤ r := by
  by_contra! hc
  have he := real_inner_self_eq_norm_sq (b - w)
  rw [inner_sub_left] at he
  nlinarith [hb (b - w), hw (b - w)]

theorem certified {k q z d : ℝ}
    (hq : 0.4187 < q ∧ q < 0.4188)
    (hz : |z - q| ≤ 0.0001) (hd : 0 ≤ d ∧ d ≤ 0.001)
    (hk : z - k = d ^ 2) : 0.418 < k ∧ k < 0.419 := by
  obtain ⟨_,_⟩ := abs_le.mp hz
  constructor <;> nlinarith [hq.1, hq.2, hd.1, hd.2]

end RotationCubic
