module
public import LeanSmallProblems.BlackHoles.RotationSplit
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Calculus.MeanValue

/-! # A common analytic inverse near a compact family of exact solutions

The neighborhood is uniform on the given compact set. The inverse is
unique among solutions lying in one open set in the space of profiles.
No global injectivity away from that set is assumed.
-/
@[expose] public section
noncomputable section
namespace RotationBridge
open Set Filter Topology Metric Function RotationConvergence

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def Regular (F : X → Y) (x : X) : Prop :=
  AnalyticAt ℝ F x ∧ ∃ L : X ≃L[ℝ] Y, L.toContinuousLinearMap = fderiv ℝ F x

theorem inverse {F : X → Y} {x : X} (h : Regular F x) :
    ∃ g : Y → X, AnalyticAt ℝ g (F x) ∧ g (F x) = x ∧
      (∀ᶠ z in 𝓝 x, g (F z) = z) ∧ (∀ᶠ y in 𝓝 (F x), F (g y) = y) := by
  obtain ⟨ha, L, hl⟩ := h
  have hd : HasStrictFDerivAt F L.toContinuousLinearMap x := by
    rw [hl]
    exact ha.hasStrictFDerivAt
  let R := hd.toOpenPartialHomeomorph F
  have hx : x ∈ R.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  obtain ⟨p, hp⟩ := ha
  have h1 : p 1 = (continuousMultilinearCurryFin1 ℝ X Y).symm L.toContinuousLinearMap :=
    (continuousMultilinearCurryFin1 ℝ X Y).eq_symm_apply.mpr
      (hp.hasFDerivAt.unique hd.hasFDerivAt)
  exact ⟨R.symm, (R.hasFPowerSeriesAt_symm hx hp (i := L) h1).analyticAt,
    R.left_inv hx, hd.eventually_left_inverse, hd.eventually_right_inverse⟩

def Tube (F : X → Y) (K : Set X) : Prop :=
  ∃ (U : Set X) (ε : ℝ) (G : Y → X), IsOpen U ∧ K ⊆ U ∧ InjOn F U ∧ 0 < ε ∧
    (∀ x ∈ K, G (F x) = x) ∧
    ∀ y ∈ thickening ε (F '' K), AnalyticAt ℝ G y ∧ G y ∈ U ∧ F (G y) = y

/-- The local branches agree on a common neighborhood, without assuming
that independently chosen inverse neighborhoods agree on their overlaps. -/
theorem glue {F : X → Y} {K : Set X} (hk : IsCompact K)
    (hi : InjOn F K) (hr : ∀ x ∈ K, Regular F x) : Tube F K := by
  have hc (x : X) (hx : x ∈ K) := (hr x hx).1.continuousAt
  have loc (x : X) (hx : x ∈ K) : ∃ u ∈ 𝓝 x, InjOn F u := by
    obtain ⟨g, _, _, hg, _⟩ := inverse (hr x hx)
    exact ⟨{z | g (F z) = z}, hg, (show LeftInvOn g F {z | g (F z) = z} from
      fun _ hz => hz).injOn⟩
  obtain ⟨U, hu, sub, inj⟩ := hi.exists_isOpen_superset hk hc loc
  let G := invFunOn F U
  have hG : LeftInvOn G F U := inj.leftInvOn_invFunOn
  let V := {y | AnalyticAt ℝ G y ∧ G y ∈ U ∧ F (G y) = y}
  have hV : F '' K ⊆ interior V := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨g, ha, h0, _, hg⟩ := inverse (hr x hx)
    have hgU : ∀ᶠ y in 𝓝 (F x), g y ∈ U :=
      ha.continuousAt.eventually (hu.eventually_mem (h0.symm ▸ sub hx))
    have he : g =ᶠ[𝓝 (F x)] G := by
      filter_upwards [hgU, hg] with y hy hf
      exact (hG hy).symm.trans (congrArg G hf)
    have hA := (ha.congr he).eventually_analyticAt
    apply mem_interior_iff_mem_nhds.mpr
    change ∀ᶠ y in 𝓝 (F x), AnalyticAt ℝ G y ∧ G y ∈ U ∧ F (G y) = y
    filter_upwards [hA, he, hgU, hg] with y hy heq hm hf
    exact ⟨hy, heq ▸ hm, heq ▸ hf⟩
  have hK := hk.image_of_continuousOn (fun x hx => (hc x hx).continuousWithinAt)
  obtain ⟨ε, hε, hsub⟩ := hK.exists_thickening_subset_open isOpen_interior hV
  exact ⟨U, ε, G, hu, sub, inj, hε, fun _ hx => hG (sub hx),
    fun _ hy => interior_subset (hsub hy)⟩

section Charged
open RotationCoupling RotationSplit RotationJacobi
variable {A ι κ ν : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [Fintype ι] [Fintype κ] [Fintype ν]

omit [CompleteSpace X] in
theorem translated_derivative (D : Data X A ι κ) (k : X) :
    fderiv ℝ (shift D k) 0 = fderiv ℝ (eqs D) k := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) (0 : X)).const_add k
  have hd := ((RotationCoupling.analytic D (k + 0)).differentiableAt.hasFDerivAt.comp 0 h
    ).sub_const (eqs D k)
  unfold shift
  simpa [Function.comp_def] using hd.fderiv

/-- Sufficient conditions at a charged, rotating, balanced background. -/
theorem charged (D : Data X A ι κ) (k : X) {h : ℝ} (hh : 0 < h)
    {s : ν → ℝ} (hs : ∀ i, s i ^ 2 ≤ 1) (fields : X → RotationSplit.Profile ν)
    (T : X ≃L[ℝ] Output A ι κ)
    (hc : IsCompactOperator (T.toContinuousLinearMap - fderiv ℝ (eqs D) k))
    (faithful : ∀ z, D.par z = 0 →
      (∀ r, h < r → ∀ y ∈ Icc (-1 : ℝ) 1, Vanishes (fields z r y)) → z = 0)
    (flux : ∀ z, fderiv ℝ (eqs D) k z = 0 → Flux h s (fields z)) :
    Regular (eqs D) k ∧ ∀ p : Params ι, Converges (shift D k) (p, 0) := by
  have he := translated_derivative D k
  have hz (z : X) (hz : fderiv ℝ (eqs D) k z = 0) : z = 0 :=
    faithful z (fixed_parameters D k z (by rwa [he])) (zero_kernel hh hs (flux z hz))
  refine ⟨⟨RotationCoupling.analytic D k, linear_inverse _ T hc hz⟩, ?_⟩
  intro p
  apply converge _ (shifted_analytic D k) (by simp [shift]) T
  · rwa [he]
  · rwa [he]

end Charged

theorem uniform_lipschitz {G : Y → X} {K : Set Y}
    (hk : IsCompact K) (ha : ∀ y ∈ K, AnalyticAt ℝ G y) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ y ∈ K, ∀ u ∈ ball y δ, ∀ v ∈ ball y δ,
      ‖G v - G u‖ ≤ C * ‖v - u‖ := by
  have hc : ContinuousOn (fderiv ℝ G) K :=
    fun y hy => (ha y hy).fderiv.continuousAt.continuousWithinAt
  obtain ⟨c, hbound⟩ := hk.exists_bound_of_continuousOn hc
  let C := |c| + 1
  let V := {y | AnalyticAt ℝ G y ∧ ‖fderiv ℝ G y‖ < C}
  have hsub : K ⊆ interior V := by
    intro y hy
    have h : ‖fderiv ℝ G y‖ < C :=
      ((hbound y hy).trans (le_abs_self c)).trans_lt (lt_add_one _)
    exact mem_interior_iff_mem_nhds.mpr ((ha y hy).eventually_analyticAt.and
      ((ha y hy).fderiv.continuousAt.norm.eventually (gt_mem_nhds h)))
  obtain ⟨δ, hδ, hs⟩ := hk.exists_thickening_subset_open isOpen_interior hsub
  refine ⟨C, δ, by unfold C; positivity, hδ, ?_⟩
  intro y hy u hu v hv
  have hh : ball y δ ⊆ V := (ball_subset_thickening hy δ).trans (hs.trans interior_subset)
  exact (convex_ball y δ).norm_image_sub_le_of_norm_fderiv_le
    (fun _ hz => (hh hz).1.differentiableAt) (fun _ hz => (hh hz).2.le) hu hv

/-- Uniform error estimate for a trial solution, for example the
Kerr–Newman fields evaluated at off-balance charges. -/
theorem trial_error {F : X → Y} {K : Set X} (hk : IsCompact K)
    (hi : InjOn F K) (hr : ∀ x ∈ K, Regular F x) :
    ∃ (U : Set X) (G : Y → X) (C δ : ℝ),
      IsOpen U ∧ K ⊆ U ∧ InjOn F U ∧ 0 < C ∧ 0 < δ ∧
      ∀ x ∈ K, ∀ y ∈ ball (F x) δ, AnalyticAt ℝ G y ∧ G y ∈ U ∧ F (G y) = y ∧
        ∀ z ∈ U, F z ∈ ball (F x) δ → ‖G y - z‖ ≤ C * ‖y - F z‖ := by
  obtain ⟨U, ε, G, hu, sub, inj, hε, _, sol⟩ := glue hk hi hr
  have hK := hk.image_of_continuousOn (f := F) (fun x hx =>
    (hr x hx).1.continuousAt.continuousWithinAt)
  obtain ⟨C, d, hc, hd, hG⟩ := uniform_lipschitz (G := G) hK
    (fun y hy => (sol y (ball_subset_thickening hy ε (mem_ball_self hε))).1)
  refine ⟨U, G, C, min d ε, hu, sub, inj, hc, lt_min hd hε, ?_⟩
  intro x hx y hy
  have hx' := mem_image_of_mem F hx
  have hh : ball (F x) (min d ε) ⊆ thickening ε (F '' K) :=
    (ball_subset_ball (min_le_right _ _)).trans (ball_subset_thickening hx' ε)
  obtain ⟨ha, hm, he⟩ := sol y (hh hy)
  refine ⟨ha, hm, he, ?_⟩
  intro z hz hF
  obtain ⟨_, hg, he'⟩ := sol (F z) (hh hF)
  have hl := hG (F x) hx' (F z) (ball_subset_ball (min_le_left _ _) hF)
    y (ball_subset_ball (min_le_left _ _) hy)
  rwa [inj hg hz he'] at hl

/-- A large-radius observation of the scalar equation gives a lower bound
on the profile norm, provided the limiting source has a relative error. -/
theorem detection {B : Y} {Z D : ℝ} {R : Y} (h1 : ‖R - (2 : ℝ) • B‖ ≤ ‖B‖)
    (h2 : ‖R‖ ≤ D * Z) : ‖B‖ ≤ D * Z := by
  have hn := norm_sub_norm_le ((2 : ℝ) • B) R
  rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hn
  linarith

end RotationBridge
