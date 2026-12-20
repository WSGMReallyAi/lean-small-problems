module
public import LeanSmallProblems.BlackHoles.RotationAxisSpread

/-! # Eliminating the potentials in the zero twist velocity sector -/
@[expose] public section
noncomputable section
namespace RotationAxisEliminate
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A fixed displacement in a weighted energy space. -/
theorem least_cost {d e : E} {m c : ℝ} (he : ‖e‖ ^ 2 = m)
    (hd : ⟪d, e⟫ = c * m) :
    ‖d‖ ^ 2 = c ^ 2 * m + ‖d - c • e‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, he, hd]
  ring

/-- v is orthogonal to the constants.  u is a centered reading and w its mean. -/
theorem center (v u w : E) (hu : ⟪u, w⟫ = 0) (hv : ⟪v, w⟫ = 0) :
    ‖v‖ ^ 2 - 4 * ⟪v, u + w⟫ + 2 * ‖u + w‖ ^ 2 =
      ‖v - (2 : ℝ) • u‖ ^ 2 - 2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  rw [inner_add_right, norm_add_sq_real, hu, hv, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem minimum (u w : E) (hu : ⟪u, w⟫ = 0) (d : ℝ) :
    (∀ v : E, ⟪v, w⟫ = 0 →
      0 ≤ d + (‖v‖ ^ 2 - 4 * ⟪v, u + w⟫ + 2 * ‖u + w‖ ^ 2)) ↔
      2 * ‖u‖ ^ 2 ≤ d + 2 * ‖w‖ ^ 2 := by
  constructor
  · intro h
    have hv : ⟪(2 : ℝ) • u, w⟫ = 0 := by rw [real_inner_smul_left, hu, mul_zero]
    specialize h _ hv
    rw [center _ _ _ hu hv, sub_self, norm_zero] at h
    linarith
  intro h v hv
  rw [center _ _ _ hu hv]
  linarith [sq_nonneg ‖v - (2 : ℝ) • u‖]

/-- The reciprocal integral in the nonlinear energy comparison. -/
theorem exhaustion {m r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b) :
    (m + b) ^ 2 / (r + b) - (m + b) - (m ^ 2 / r - m) =
      -(b * (m - r) ^ 2) / (r * (r + b)) := by
  have hp : 0 < r + b := by positivity
  field_simp
  ring

theorem curvature_term (r z dz b db : ℝ) :
    r * (dz + b * z) ^ 2 -
      (r * b ^ 2 * z ^ 2 + r * db * z ^ 2 + 2 * r * b * z * dz) =
    r * dz ^ 2 - r * db * z ^ 2 := by ring

theorem contact (η ψ dψ χ dχ f g : ℝ) :
    η - 4 * (g * χ + ψ * dχ) =
    (η - 4 * (dψ * f + ψ * dχ)) + 4 * (dψ * f - g * χ) := by ring

/-- Add one square to a negative plane. A negative direction survives. -/
theorem survives (q : ℝ → ℝ → ℝ) (a b c : ℝ)
    (h : ∀ x y, x ≠ 0 ∨ y ≠ 0 → q x y < 0) :
    ∃ x y, q x y + c * (a * x + b * y) ^ 2 < 0 := by
  by_cases ha : a = 0
  · refine ⟨1, 0, ?_⟩
    simpa [ha] using h 1 0 (Or.inl one_ne_zero)
  refine ⟨b, -a, ?_⟩
  have hz : a * b + b * -a = 0 := by ring
  rw [hz]
  simpa using h b (-a) (Or.inr (neg_ne_zero.mpr ha))

end RotationAxisEliminate
