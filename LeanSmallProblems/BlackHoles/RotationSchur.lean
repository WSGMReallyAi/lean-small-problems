module
public import LeanSmallProblems.BlackHoles.RotationSpectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Elimination of the electromagnetic variables and localized negative tests -/
@[expose] public section
noncomputable section
namespace RotationSchur
open scoped RealInnerProductSpace InnerProductSpace
open ContinuousLinearMap RotationSpectrum
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

def schur (G : E →L[ℝ] F) (C : E →L[ℝ] E) := (adjoint G).comp G - C

def modes (G : E →L[ℝ] F) (C : E →L[ℝ] E) :=
  {s : ℝ | 0 < s ∧ ∃ (u : E) (v : F), (u ≠ 0 ∨ v ≠ 0) ∧
    v + s • G u = 0 ∧ u + s • (adjoint G) v + (s ^ 2) • C u = 0}

theorem eliminate (G : E →L[ℝ] F) (C : E →L[ℝ] E) :
    modes G C = critical (schur G C) := by
  ext s
  have eq (x : E) :
      x + s • (adjoint G) (-(s • G x)) + (s ^ 2) • C x = x - (s ^ 2) • schur G C x := by
    simp only [schur, sub_apply, comp_apply, map_neg, map_smul, smul_neg, smul_smul,
      smul_sub, pow_two]
    abel
  constructor
  · rintro ⟨hp, x, y, hn, he, hu⟩
    rw [eq_neg_of_add_eq_zero_left he, eq] at hu
    refine ⟨hp, x, ?_, (sub_eq_zero.mp hu).symm⟩
    rintro rfl
    simp_all
  · rintro ⟨hp, x, hn, he⟩
    exact ⟨hp, x, -(s • G x), .inl hn, neg_add_cancel _, by rw [eq, he, sub_self]⟩

def trial (G : E →L[ℝ] F) (C : E →L[ℝ] E) (u : E) (v : F) :=
  ⟪v, v⟫ + 2 * ⟪G u, v⟫ + ⟪C u, u⟫

theorem complete (G : E →L[ℝ] F) (C : E →L[ℝ] E) (u : E) (v : F) :
    trial G C u v = ⟪v + G u, v + G u⟫ - ⟪schur G C u, u⟫ := by
  simp only [trial, schur, sub_apply, comp_apply, inner_sub_left, adjoint_inner_left,
    inner_add_left, inner_add_right, real_inner_comm v (G u)]
  ring

theorem exceptional (G : E →L[ℝ] F) (C : E →L[ℝ] E)
    (hg : IsCompactOperator G) (hc : IsCompactOperator C) (hs : C.IsSymmetric)
    (ht : ∀ L : Submodule ℝ E, FiniteDimensional ℝ L →
      ∃ u ∈ Lᗮ, ∃ v, trial G C u v < 0) : (modes G C).Infinite := by
  rw [eliminate]
  have h : IsCompactOperator (schur G C) := (hg.clm_comp (adjoint G)).sub hc
  have h' : (schur G C).IsSymmetric := by
    intro x y
    change ⟪schur G C x, y⟫ = ⟪x, schur G C y⟫
    simp only [schur, sub_apply, comp_apply, inner_sub_left, inner_sub_right,
      adjoint_inner_left, adjoint_inner_right]
    rw [show ⟪C x, y⟫ = ⟪x, C y⟫ from hs x y]
  apply infinite_critical h h'
  intro L hL
  obtain ⟨u, hu, v, hv⟩ := ht L hL
  rw [complete] at hv
  exact ⟨u, hu, by linarith [show 0 ≤ ⟪v + G u, v + G u⟫ from real_inner_self_nonneg]⟩

/-- Estimate for the uncoupled electromagnetic energy, in one derivative direction. -/
theorem magnetic (de db e b w : ℝ) :
    (de ^ 2 + db ^ 2) / 4 + w ^ 2 * (e ^ 2 + b ^ 2) / 6 ≤
      de ^ 2 + db ^ 2 + w * (e * db - b * de) + w ^ 2 * (e ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (3 * de - 2 * w * b), sq_nonneg (3 * db + 2 * w * e)]

/-- Choice of scalar for a compactly supported electric test.
a is X·D₊e, Z is the electromagnetic density. -/
theorem localized {Z : ℝ} (hz : 0 < Z) (a l : ℝ) :
    l + 4 * (-a / Z) * a + 2 * Z * (-a / Z) ^ 2 = l - 2 * a ^ 2 / Z := by
  field_simp
  ring

theorem principal {K B Z A Q : ℝ} (hz : 0 < Z) (hq : 0 < Q)
    (hx : A = Q * K ^ 2) (ht : Z = Q * (K ^ 2 + B)) (hb : B < K ^ 2) :
    1 - 2 * A / Z < 0 := by
  have hp : Z < 2 * A := by rw [hx, ht]; nlinarith
  exact sub_neg.mpr ((one_lt_div hz).mpr hp)

end RotationSchur
