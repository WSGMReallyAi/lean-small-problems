module
public import LeanSmallProblems.BlackHoles.RotationExceptions
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Sequences

/-! # Global nonlinear continuation from an expansive map with Fredholm derivative -/
@[expose] public section
noncomputable section
namespace RotationGlobalInverse
open Set Filter Topology RotationBridge RotationConvergence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : X → X}

def Expands (F : X → X) := ∀ x y, ‖x - y‖ ≤ ‖F x - F y‖

theorem derivative_bound (h : Expands F) {x : X} (ha : AnalyticAt ℝ F x) (v : X) :
    ‖v‖ ≤ ‖fderiv ℝ F x v‖ := by
  have hl := ha.differentiableAt.hasFDerivAt.lim v
    (c := fun t : ℝ => t) tendsto_norm_atTop_atTop
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hl.norm
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with t ht
  have hb := mul_le_mul_of_nonneg_left (h (x + t⁻¹ • v) x) (norm_nonneg t)
  rw [← norm_smul, add_sub_cancel_left, smul_inv_smul₀ ht, ← norm_smul] at hb
  exact hb

omit [NormedSpace ℝ X] in
theorem injective (h : Expands F) : Function.Injective F := by
  intro x y he
  have hb := h x y
  rw [he, sub_self, norm_zero] at hb
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)

variable [CompleteSpace X]

omit [NormedSpace ℝ X] in
theorem closed (h : Expands F) (hc : Continuous F) : IsClosed (range F) := by
  apply isClosed_of_closure_subset
  intro y hy
  obtain ⟨v, hv, hl⟩ := mem_closure_iff_seq_limit.mp hy
  choose u hu using hv
  have hseq : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq ε he
    refine ⟨N, fun m hm n hn => ?_⟩
    have hd := h (u m) (u n)
    rw [hu, hu, ← dist_eq_norm, ← dist_eq_norm] at hd
    exact hd.trans_lt (hN m hm n hn)
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hseq
  refine ⟨x, tendsto_nhds_unique ((hc.tendsto x).comp hx) ?_⟩
  simpa only [Function.comp_def, hu] using (show Tendsto v atTop (𝓝 y) from hl)

theorem regular (h : Expands F) {x : X} (ha : AnalyticAt ℝ F x)
    (hk : IsCompactOperator ((1 : X →L[ℝ] X) - fderiv ℝ F x)) :
    Regular F x := by
  refine ⟨ha, linear_inverse _ (ContinuousLinearEquiv.refl ℝ X) hk ?_⟩
  intro v hv
  have hb := derivative_bound h ha v
  rw [hv, norm_zero] at hb
  exact norm_le_zero_iff.mp hb

/-- No bound on the norm of the compact part of the derivative is required. -/
theorem global_inverse (h : Expands F) (ha : ∀ x, AnalyticAt ℝ F x)
    (hk : ∀ x, IsCompactOperator ((1 : X →L[ℝ] X) - fderiv ℝ F x)) :
    ∃ G : X → X, Function.LeftInverse G F ∧ Function.RightInverse G F ∧
      (∀ y, AnalyticAt ℝ G y) ∧ ∀ u v, ‖G u - G v‖ ≤ ‖u - v‖ := by
  have ho : IsOpen (range F) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,rfl⟩
    obtain ⟨g,_,_,_,hr⟩ := inverse (regular h (ha x) (hk x))
    exact Filter.mem_of_superset hr fun y hy => ⟨g y,hy⟩
  have hh : IsClopen (range F) :=
    ⟨closed h (continuous_iff_continuousAt.mpr fun x => (ha x).continuousAt), ho⟩
  have hs : Function.Surjective F := Set.range_eq_univ.mp (hh.eq_univ (range_nonempty F))
  let G := Function.invFun F
  have hl : Function.LeftInverse G F := Function.leftInverse_invFun (injective h)
  have hr : Function.RightInverse G F := Function.rightInverse_invFun hs
  refine ⟨G,hl,hr,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := hs y
    obtain ⟨g,hg,_,_,hg'⟩ := inverse (regular h (ha x) (hk x))
    apply hg.congr
    filter_upwards [hg'] with z hz
    exact injective h (hz.trans (hr z).symm)
  · intro u v
    have hb := h (G u) (G v)
    rwa [hr u, hr v] at hb

end RotationGlobalInverse
