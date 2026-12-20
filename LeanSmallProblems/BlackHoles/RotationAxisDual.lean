module
public import LeanSmallProblems.BlackHoles.RotationAxisSpread

/-! # Dual criterion with the finite-rank mean correction -/
@[expose] public section
noncomputable section
namespace RotationAxisDual
open scoped RealInnerProductSpace

variable {E H F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem twice (x y : E) : 4 * ⟪x, y⟫ ≤ ‖x‖ ^ 2 + 4 * ‖y‖ ^ 2 := by
  have h := sq_nonneg ‖x - (2 : ℝ) • y‖
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

/-- K sends a flat derivative to the centered row readings.  T records
the part of the row means that a common constant cannot remove. -/
theorem dual (K : E → H) (T : E → F) (L : H → E)
    (pair : ∀ p g, ⟪p, K g⟫ = ⟪g, L p⟫ + 2 * ⟪T g, T (L p)⟫) :
    (∀ g, 2 * ‖K g‖ ^ 2 ≤ ‖g‖ ^ 2 + 2 * ‖T g‖ ^ 2) ↔
    (∀ p, 2 * ⟪p, K (L p)⟫ ≤ ‖p‖ ^ 2) := by
  have diag (p : H) := pair p (L p)
  simp only [real_inner_self_eq_norm_sq] at diag
  constructor
  · intro h p
    linarith only [twice p (K (L p)), diag p, h (L p)]
  intro h g
  have e := pair (K g) g
  rw [real_inner_self_eq_norm_sq] at e
  linarith only [twice g (L (K g)), twice (T g) (T (L (K g))), e, diag (K g), h (K g)]

omit [InnerProductSpace ℝ F] in
theorem correction (S l : E) (t : F)
    (h : ⟪S, l⟫ = ‖l‖ ^ 2 + 2 * ‖t‖ ^ 2) :
    2 * ‖S‖ ^ 2 - 2 * ⟪S, l⟫ = 2 * ‖S - l‖ ^ 2 + 4 * ‖t‖ ^ 2 := by
  rw [norm_sub_sq_real]
  linarith

theorem mean_min (v u : F) (h : ⟪v, u⟫ = 0) :
    ‖v‖ ^ 2 ≤ ‖v + u‖ ^ 2 := by
  rw [norm_add_sq_real, h]
  linarith [sq_nonneg ‖u‖]

theorem no_correction (S l : E)
    (h : ∀ g, ⟪g, S⟫ = ⟪g, l⟫) : S = l := by
  have e := h (S - l)
  have z : ‖S - l‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_right, e, sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp z))

end RotationAxisDual
