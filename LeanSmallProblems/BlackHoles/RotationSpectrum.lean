module
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Exceptional couplings for a compact symmetric Schur complement
The infinite positive index hypothesis is supplied by localized electric
variations in notes/rotation-strength.md. -/
@[expose] public section
noncomputable section
namespace RotationSpectrum
open Module End Submodule
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {T : E →L[ℝ] E}

def positive (T : E →L[ℝ] E) := {μ : ℝ | 0 < μ ∧ HasEigenvalue T.toLinearMap μ}

def critical (T : E →L[ℝ] E) :=
  {s : ℝ | 0 < s ∧ ∃ u : E, u ≠ 0 ∧ (s ^ 2) • T u = u}

theorem detected (hc : IsCompactOperator T) (hs : T.IsSymmetric) (x : E)
    (hx : 0 < ⟪T x, x⟫) :
    ∃ μ ∈ positive T, ∃ y ∈ eigenspace T.toLinearMap μ, ⟪y, x⟫ ≠ 0 := by
  classical
  let F (μ : ℝ) := eigenspace T.toLinearMap μ
  have (μ : ℝ) : CompleteSpace (F μ) := by
    have : IsClosed (F μ : Set E) := T.isClosed_eigenspace μ
    exact IsClosed.completeSpace_coe
  have decomp := IsHilbertSum.mkInternal (F := F) hs.orthogonalFamily_eigenspaces (by
    unfold F
    rw [← orthogonal_orthogonal_eq_closure, T.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs,
      bot_orthogonal_eq_top])
  let w := decomp.linearIsometryEquiv x
  let y (μ : ℝ) : E := w μ
  have hy : HasSum y x := by
    have h := decomp.hasSum_linearIsometryEquiv_symm (decomp.linearIsometryEquiv x)
    rw [LinearIsometryEquiv.symm_apply_apply] at h
    exact h
  have diag (μ : ℝ) : ⟪y μ, x⟫ = ⟪y μ, y μ⟫ := by
    have hh : HasSum (fun ν => ⟪y μ, y ν⟫) ⟪y μ, x⟫ := hy.mapL (innerSL ℝ (y μ))
    rw [← hh.tsum_eq]
    exact tsum_eq_single μ fun ν hn => hs.orthogonalFamily_eigenspaces hn.symm (w μ) (w ν)
  by_contra! hn
  have ht : HasSum (fun μ => ⟪T x, y μ⟫) ⟪T x, x⟫ := hy.mapL (innerSL ℝ (T x))
  apply hx.not_ge
  refine hasSum_le (g := fun _ : ℝ => (0 : ℝ)) (fun μ => ?_) ht hasSum_zero
  have hm : y μ ∈ eigenspace T.toLinearMap μ := (w μ).property
  have he : T (y μ) = μ • y μ := mem_eigenspace_iff.mp hm
  rw [real_inner_comm, ← show ⟪T (y μ), x⟫ = ⟪y μ, T x⟫ from hs _ _, he, real_inner_smul_left]
  by_cases hp : 0 < μ
  · by_cases hz : y μ = 0
    · simp [hz]
    have hh : HasEigenvalue T.toLinearMap μ := hasEigenvalue_of_hasEigenvector ⟨hm, hz⟩
    rw [hn μ ⟨hp, hh⟩ (y μ) hm, mul_zero]
  · rw [diag]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hp) real_inner_self_nonneg

theorem infinite_positive (hc : IsCompactOperator T) (hs : T.IsSymmetric)
    (hi : ∀ L : Submodule ℝ E, FiniteDimensional ℝ L →
      ∃ x ∈ Lᗮ, 0 < ⟪T x, x⟫) : (positive T).Infinite := by
  intro hf
  have := hf.to_subtype
  let F (μ : positive T) := eigenspace T.toLinearMap μ.val
  have (μ : positive T) : FiniteDimensional ℝ (F μ) :=
    T.finite_dimensional_eigenspace hc μ.val μ.property.1.ne'
  obtain ⟨x, hx, hp⟩ := hi (⨆ μ, F μ) (by infer_instance)
  obtain ⟨μ, hm, y, hy, he⟩ := detected hc hs x hp
  exact he (hx y (le_iSup F ⟨μ, hm⟩ hy))

theorem infinite_critical (hc : IsCompactOperator T) (hs : T.IsSymmetric)
    (hi : ∀ L : Submodule ℝ E, FiniteDimensional ℝ L →
      ∃ x ∈ Lᗮ, 0 < ⟪T x, x⟫) : (critical T).Infinite := by
  intro h
  apply infinite_positive hc hs hi
  apply (h.image (fun s => (s ^ 2)⁻¹)).subset
  rintro μ ⟨hp, he⟩
  obtain ⟨u, hu, hn⟩ := he.exists_hasEigenvector
  have ht : T u = μ • u := mem_eigenspace_iff.mp hu
  refine ⟨(Real.sqrt μ)⁻¹, ⟨by positivity, u, hn, ?_⟩, ?_⟩
  · rw [ht, smul_smul, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne', one_smul]
  · simp [inv_pow, Real.sq_sqrt hp.le]

end RotationSpectrum
