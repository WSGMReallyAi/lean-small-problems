module
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import LeanSmallProblems.BlackHoles.RotationSchur

/-! # The first positive coupling as an attained spectral threshold -/
@[expose] public section
noncomputable section
namespace RotationFirst
open RotationSpectrum RotationSchur Module End Submodule
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {T : E →L[ℝ] E}

theorem rayleigh (hc : IsCompactOperator T) (hs : T.IsSymmetric)
    {a : ℝ} (ha : 0 < a) (hb : ∀ μ ∈ positive T, μ ≤ a) (x : E) :
    ⟪T x, x⟫ ≤ a * ⟪x, x⟫ := by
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
  have ht : HasSum (fun μ => ⟪T x, y μ⟫) ⟪T x, x⟫ := hy.mapL (innerSL ℝ (T x))
  have hu : HasSum (fun μ => ⟪x, y μ⟫) ⟪x, x⟫ := hy.mapL (innerSL ℝ x)
  refine hasSum_le (fun μ => ?_) ht (hu.mul_left a)
  have hm : y μ ∈ eigenspace T.toLinearMap μ := (w μ).property
  have he : T (y μ) = μ • y μ := mem_eigenspace_iff.mp hm
  rw [real_inner_comm, ← show ⟪T (y μ), x⟫ = ⟪y μ, T x⟫ from hs _ _, he,
    real_inner_smul_left, real_inner_comm (y μ) x, diag]
  by_cases hz : y μ = 0
  · simp [hz]
  have hm' : μ ≤ a := by
    rcases le_or_gt μ 0 with h|h
    · exact h.trans ha.le
    exact hb μ ⟨h, hasEigenvalue_of_hasEigenvector ⟨hm, hz⟩⟩
  exact mul_le_mul_of_nonneg_right hm' real_inner_self_nonneg

theorem criterion (hc : IsCompactOperator T) {s : ℝ} (hs : 0 < s) :
    s ∈ critical T ↔ (s ^ 2)⁻¹ ∈ spectrum ℝ T := by
  rw [← hc.hasEigenvalue_iff_mem_spectrum (by positivity : (s ^ 2)⁻¹ ≠ 0)]
  constructor
  · rintro ⟨_, u, hn, he⟩
    refine hasEigenvalue_of_hasEigenvector (x := u) ⟨mem_eigenspace_iff.mpr ?_, hn⟩
    change T u = _
    exact (inv_smul_eq_iff₀ (by positivity : s ^ 2 ≠ 0)).mpr he.symm |>.symm
  · intro h
    obtain ⟨u, hu, hn⟩ := h.exists_hasEigenvector
    have he : T u = (s ^ 2)⁻¹ • u := mem_eigenspace_iff.mp hu
    exact ⟨hs, u, hn, by rw [he, smul_inv_smul₀ (by positivity : s ^ 2 ≠ 0)]⟩

theorem first (hc : IsCompactOperator T) (hs : T.IsSymmetric)
    {b : ℝ} (hb : 0 < b) {x : E} (hx : ⟪x, x⟫ < b ^ 2 * ⟪T x, x⟫) :
    ∃ s, IsLeast (critical T) s ∧ s < b ∧ ∀ y : E, s ^ 2 * ⟪T y, y⟫ ≤ ⟪y, y⟫ := by
  have hp : 0 < ⟪T x, x⟫ := pos_of_mul_pos_right
    (lt_of_le_of_lt real_inner_self_nonneg hx) (sq_nonneg _)
  obtain ⟨ν, hν, _⟩ := detected hc hs x hp
  have he (μ : ℝ) (hm : μ ∈ positive T) : μ ∈ spectrum ℝ T :=
    (hc.hasEigenvalue_iff_mem_spectrum hm.1.ne').mp hm.2
  obtain ⟨a, ha, hmax⟩ := (spectrum.isCompact ℝ T).exists_isMaxOn
    ⟨ν, he ν hν⟩ continuousOn_id
  have h0 : 0 < a := hν.1.trans_le (hmax (he ν hν))
  have hr := rayleigh hc hs h0 (fun μ hm => hmax (he μ hm))
  let s := (Real.sqrt a)⁻¹
  have hs' : 0 < s := by unfold s; positivity
  have ha' : (s ^ 2)⁻¹ = a := by simp [s, inv_pow, Real.sq_sqrt h0.le]
  have hbound (y : E) : s ^ 2 * ⟪T y, y⟫ ≤ ⟪y, y⟫ := by
    have ht := hr y
    rw [← ha'] at ht
    exact (le_inv_mul_iff₀ (by positivity : 0 < s ^ 2)).mp ht
  refine ⟨s, ⟨(criterion hc hs').mpr (ha' ▸ ha), ?_⟩, ?_, hbound⟩
  · intro t ht
    have ht' : 0 < t := ht.1
    have hle : (t ^ 2)⁻¹ ≤ a := hmax ((criterion hc ht').mp ht)
    rw [← ha', inv_le_inv₀ (by positivity) (by positivity)] at hle
    nlinarith
  · have hl := lt_of_le_of_lt (hbound x) hx
    nlinarith [lt_of_mul_lt_mul_right hl hp.le]

end RotationFirst
