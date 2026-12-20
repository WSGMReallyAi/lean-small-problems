module

public import LeanSmallProblems.CHSH.SpinBranches

/-! # Residual area and the transition bonus -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Coherent
open Tilt Width

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v p q e h k : E}

lemma split_three (x y z t : E) :
    ∃ (w : E) (a b c : ℝ), t = w + a • x + b • y + c • z ∧
      ⟪x, w⟫ = 0 ∧ ⟪y, w⟫ = 0 ∧ ⟪z, w⟫ = 0 ∧ ⟪t, w⟫ = ⟪w, w⟫ := by
  classical
  let S : Set E := {x, y, z}
  let V := Submodule.span ℝ S
  let _ : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (by simp [S])
  let w := t - V.starProjection t
  have orth (u) (hu : u ∈ S) : ⟪u, w⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero _ _ (Submodule.subset_span hu)
  have mem : V.starProjection t ∈ Submodule.span ℝ ({x, y, z} : Set E) :=
    (V.orthogonalProjectionOnto t).property
  obtain ⟨a, p, hp, ha⟩ := Submodule.mem_span_insert.mp mem
  obtain ⟨b, d, hd, hb⟩ := Submodule.mem_span_insert.mp hp
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hd
  have eq : t = w + a • x + b • y + c • z := by
    unfold w
    rw [ha, hb, ← hc]
    abel
  refine ⟨w, a, b, c, eq, orth x (by simp [S]), orth y (by simp [S]),
    orth z (by simp [S]), ?_⟩
  have xx := orth x (by simp [S])
  have yy := orth y (by simp [S])
  have zz := orth z (by simp [S])
  simp only [eq, inner_add_left, real_inner_smul_left, xx, yy, zz, mul_zero, add_zero]

lemma residual_unit {x z : E} (hx : 0 < ⟪x, x⟫) (xz : ⟪z, x⟫ = ⟪x, x⟫) :
    ∃ h : E, ⟪h, h⟫ = 1 ∧ ⟪z, h⟫ ^ 2 = ⟪x, x⟫ ∧
      ∀ y, ⟪y, x⟫ = 0 → ⟪y, h⟫ = 0 := by
  rw [real_inner_self_eq_norm_sq] at hx xz
  have pos : 0 < ‖x‖ := by nlinarith [norm_nonneg x]
  refine ⟨‖x‖⁻¹ • x, Paper.inner_unit.mpr ?_, ?_, fun y hy => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr pos), inv_mul_cancel₀ pos.ne']
  · rw [real_inner_smul_right, xz, real_inner_self_eq_norm_sq]
    field_simp
  rw [real_inner_smul_right, hy, mul_zero]

lemma area (hu : ⟪u, u⟫ = 1) (hv : ⟪v, v⟫ = 1)
    (big : 0 < gram4 u v e p) :
    ∃ h k : E, ⟪h, h⟫ = 1 ∧ ⟪k, k⟫ = 1 ∧ ⟪e, k⟫ = 0 ∧ ⟪h, k⟫ = 0 ∧
      ⟪u, h⟫ = 0 ∧ ⟪u, k⟫ = 0 ∧ ⟪v, h⟫ = 0 ∧ ⟪v, k⟫ = 0 ∧
      gram4 u v e p = (1 - ⟪u, v⟫ ^ 2) * ⟪e, h⟫ ^ 2 * ⟪p, k⟫ ^ 2 := by
  obtain ⟨x, a, b, c, ex, ux, vx, _, xe⟩ := split_three u v 0 e
  rw [smul_zero, add_zero] at ex
  obtain ⟨y, d, f, g, py, uy, vy, ey, yp⟩ := split_three u v e p
  have xy : ⟪x, y⟫ = 0 := by
    simpa only [ex, inner_add_left, real_inner_smul_left, uy, vy, mul_zero, add_zero] using ey
  have eq : gram4 u v e p = (1 - ⟪u, v⟫ ^ 2) * ⟪x, x⟫ * ⟪y, y⟫ := by
    have eq' : gram4 e u v y = gram4 x u v y := by
      simpa only [zero_smul, add_zero, ex] using shift_three x u v y a b 0
    rw [py, swap34, swap23, swap12, shift_three, swap12, swap23, swap34, swap23, swap12,
      eq', swap12, swap23]
    simp only [gram4, gram3, ux, vx, uy, vy, xy, hu, hv]
    ring
  have px : 0 < ⟪x, x⟫ := real_inner_self_nonneg.lt_of_ne (by
    intro n
    rw [eq, ← n, mul_zero, zero_mul] at big
    exact lt_irrefl _ big)
  have yy : 0 < ⟪y, y⟫ := real_inner_self_nonneg.lt_of_ne (by
    intro n
    rw [eq, ← n, mul_zero] at big
    exact lt_irrefl _ big)
  obtain ⟨h, hh, eh, hx⟩ := residual_unit px xe
  obtain ⟨k, kk, pk, ky⟩ := residual_unit yy yp
  have hk : ⟪h, k⟫ = 0 := ky h (by rw [real_inner_comm]; exact hx _ (by rwa [real_inner_comm]))
  exact ⟨h, k, hh, kk, ky _ ey, hk, hx _ ux, ky _ uy, hx _ vx, ky _ vy,
    by rw [eh, pk, eq]⟩

lemma replace (u v p q : E) (a b c d : ℝ) :
    gram4 u v ((a • u + b • v) + (c • p + d • q)) q = c ^ 2 * gram4 u v p q := by
  rw [swap23, swap12, show a • u + b • v + (c • p + d • q) =
    c • p + a • u + b • v + d • q by abel, shift_three, swap23, swap34, swap23]
  have l := shear p q v u c 0
  rw [zero_smul, add_zero] at l
  rw [l, swap23, swap34, swap23, swap12, swap23]

end CHSH.Quantum.Coherent
