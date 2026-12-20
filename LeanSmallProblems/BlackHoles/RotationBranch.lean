module
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Analytic.Constructions

/-!
# Conditional analytic branch for a preconditioned rotating boundary problem

The variables are angular momentum and the unknown profiles. After application
of the inverse triangular operator the derivative is identity minus compact.
The concrete weighted spaces and the reduction are discussed in notes/rotation-orders.md.
-/
@[expose] public section
noncomputable section
namespace RotationBranch
open Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

theorem fredholm {K : X →L[ℝ] X} (hc : IsCompactOperator K)
    (hz : ∀ x, K x = x → x = 0) :
    ∃ L : X ≃L[ℝ] X, L.toContinuousLinearMap = 1 - K := by
  rcases hc.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1:ℝ) ≠ 0) with h | h
  · obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    exact (hx.2 (hz x (by simpa using hx.apply_eq_smul))).elim
  · rw [spectrum.mem_resolventSet_iff, map_one] at h
    exact ⟨ContinuousLinearEquiv.ofUnit h.unit, h.unit_spec⟩

theorem local_solve {F : X → X} {K : X →L[ℝ] X}
    (hf : AnalyticAt ℝ F 0) (h0 : F 0 = 0) (hd : fderiv ℝ F 0 = 1 - K)
    (hc : IsCompactOperator K) (hz : ∀ x, K x = x → x = 0) :
    ∃ G : X → X, AnalyticAt ℝ G 0 ∧ G 0 = 0 ∧
      (∀ᶠ x in 𝓝 0, G (F x) = x) ∧ (∀ᶠ y in 𝓝 0, F (G y) = y) := by
  obtain ⟨L, hL⟩ := fredholm hc hz
  have hD : HasStrictFDerivAt F L.toContinuousLinearMap 0 := by
    rw [hL, ← hd]
    exact hf.hasStrictFDerivAt
  let R := hD.toOpenPartialHomeomorph F
  have hx : (0:X) ∈ R.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  obtain ⟨p, hp⟩ := hf
  have h1 : p 1 = (continuousMultilinearCurryFin1 ℝ X X).symm L.toContinuousLinearMap := by
    exact (continuousMultilinearCurryFin1 ℝ X X).eq_symm_apply.mpr
      (hp.hasFDerivAt.unique hD.hasFDerivAt)
  have ha : AnalyticAt ℝ R.symm (F 0) :=
    (R.hasFPowerSeriesAt_symm hx hp (i := L) h1).analyticAt
  have ht := hD.eventually_right_inverse
  have he := R.left_inv hx
  change R.symm (F 0) = 0 at he
  rw [h0] at ha ht he
  exact ⟨R.symm, ha, he, hD.eventually_left_inverse, ht⟩

/-- Analytic solution near zero spin. H is the nonlinear residual after
applying the inverse of the triangular part of the static linearization.
The last clause gives uniqueness in a neighborhood of the static solution. -/
theorem branch (H : ℝ × X → X) (K : (ℝ × X) →L[ℝ] (ℝ × X))
    (hf : AnalyticAt ℝ (fun z : ℝ × X => (z.1, H z)) 0) (h0 : H 0 = 0)
    (hd : fderiv ℝ (fun z : ℝ × X => (z.1, H z)) 0 = 1 - K)
    (hc : IsCompactOperator K) (hz : ∀ x, K x = x → x = 0) :
    ∃ u : ℝ → X, AnalyticAt ℝ u 0 ∧ u 0 = 0 ∧
      (∀ᶠ J in 𝓝 0, H (J, u J) = 0) ∧
      (∀ᶠ z : ℝ × X in 𝓝 0, H z = 0 → z.2 = u z.1) := by
  obtain ⟨G, ha, hg, hl, hr⟩ := local_solve hf (Prod.ext rfl h0) hd hc hz
  let i := ContinuousLinearMap.inl ℝ ℝ X
  let π := ContinuousLinearMap.snd ℝ ℝ X
  have hai : AnalyticAt ℝ G (i 0) := by rw [map_zero]; exact ha
  refine ⟨fun J => (G (J, 0)).2,
    (π.analyticAt _).comp (hai.comp (i.analyticAt 0)), ?_, ?_, ?_⟩
  · exact congrArg Prod.snd hg
  · have ht : Tendsto i (𝓝 0) (𝓝 0) := (map_zero i) ▸ i.continuous.tendsto 0
    filter_upwards [ht.eventually hr] with J hJ
    change ((G (J, 0)).1, H (G (J, 0))) = (J, (0:X)) at hJ
    have h1 : (G (J, 0)).1 = J := congrArg Prod.fst hJ
    have h2 : H ((G (J, 0)).1, (G (J, 0)).2) = 0 := congrArg Prod.snd hJ
    rwa [h1] at h2
  · filter_upwards [hl] with z hz'
    intro h
    change G (z.1, H z) = z at hz'
    rw [h] at hz'
    exact congrArg Prod.snd hz'.symm

end RotationBranch
