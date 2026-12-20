module
public import LeanSmallProblems.BlackHoles.RotationSeries

/-! Constructive power series for the inverse of a compact perturbation.
The right-hand side is J times a fixed vector. -/

@[expose] public section
noncomputable section
namespace RotationConvergence
open RotationSeries Filter Topology
open scoped NNReal ENNReal

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
theorem linear_inverse (A : X →L[ℝ] Y) (T : X ≃L[ℝ] Y)
    (hc : IsCompactOperator (T.toContinuousLinearMap - A))
    (hz : ∀ z, A z = 0 → z = 0) :
    ∃ M : X ≃L[ℝ] Y, M.toContinuousLinearMap = A := by
  let K := T.symm.toContinuousLinearMap.comp (T.toContinuousLinearMap - A)
  have he (z : X) : K z = z - T.symm (A z) := by simp [K]
  have hk : IsCompactOperator K := hc.clm_comp T.symm.toContinuousLinearMap
  have h0 (z : X) (h : K z = z) : z = 0 := by
    rw [he, sub_eq_self] at h
    exact hz z (T.symm.map_eq_zero_iff.mp h)
  obtain ⟨L, hL⟩ := RotationBranch.fredholm hk h0
  refine ⟨L.trans T, ?_⟩
  ext z
  change T (L.toContinuousLinearMap z) = _
  rw [hL, sub_apply, one_apply_eq_self, he,
    sub_sub_cancel, T.apply_symm_apply]

omit [CompleteSpace X] in
theorem geometric {P : Series X} {G : X → X} (hp : HasFPowerSeriesAt G P 0)
    {d : ℝ} (hd : 0 < d) :
    ∃ L : ℝ, 0 < L ∧ 1 / (4 * L) < d ∧ ∀ k, 2 ≤ k → ‖P k‖ ≤ L ^ (k - 1) := by
  obtain ⟨s, hs, hs'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.radius_pos
  have hs0 : 0 < s := by exact_mod_cast hs
  have hs1 : 0 < (s : ℝ) := by exact_mod_cast hs0
  obtain ⟨C, hC, h⟩ := P.norm_le_div_pow_of_pos_of_lt_radius hs0 hs'
  let a := max 1 C
  let b := max 1 (s : ℝ)⁻¹
  let L := a * b ^ 2 + d⁻¹
  have ha : 1 ≤ a := le_max_left _ _
  have hb : 1 ≤ b := le_max_left _ _
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L, hL, (div_lt_iff₀ (by positivity)).mpr ?_, fun k hk => ?_⟩
  · unfold L
    have hh := mul_inv_cancel₀ hd.ne'
    nlinarith [show 0 < d * (a * b ^ 2) by positivity]
  · refine (h k).trans ?_
    rw [div_eq_mul_inv, ← inv_pow]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity : 0 ≤ a * b ^ 2)
      (show a * b ^ 2 ≤ L by unfold L; exact le_add_of_nonneg_right (by positivity)) (k - 1))
    rw [mul_pow, ← pow_mul]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact (le_max_right _ _).trans
        (le_self_pow₀ ha (by omega : k - 1 ≠ 0))
    · exact (pow_le_pow_left₀ (by positivity) (le_max_right _ _) k).trans
        (pow_le_pow_right₀ hb (by omega))

omit [CompleteSpace X] [CompleteSpace Y] in
theorem remainder {F : X → Y} (ha : AnalyticAt ℝ F 0) (hf : F 0 = 0)
    (M : X ≃L[ℝ] Y) (hd : M.toContinuousLinearMap = fderiv ℝ F 0) :
    ∃ P : Series X, HasFPowerSeriesAt (fun z => z - M.symm (F z)) P 0 ∧
      ∀ᶠ z in 𝓝 0, HasSum (force P z) (z - M.symm (F z)) := by
  have hg : AnalyticAt ℝ (fun z => z - M.symm (F z)) 0 :=
    analyticAt_id.sub ((M.symm.toContinuousLinearMap.analyticAt _).comp ha)
  obtain ⟨P, hp⟩ := hg
  have h1 : HasFDerivAt F M.toContinuousLinearMap 0 := by
    rw [hd]; exact ha.hasStrictFDerivAt.hasFDerivAt
  have h2 := (hasFDerivAt_id (𝕜 := ℝ) (0 : X)).fun_sub (M.symm.hasFDerivAt.comp 0 h1)
  have hz : P 1 = 0 := by
    apply (continuousMultilinearCurryFin1 ℝ X X).injective
    rw [hp.hasFDerivAt.unique h2, map_zero]
    ext z
    simp
  refine ⟨P, hp, ?_⟩
  filter_upwards [hp.eventually_hasSum] with z h
  simp only [zero_add] at h
  refine h.congr_fun fun n => ?_
  unfold force
  split
  · rfl
  · have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl
    · simp [hp.coeff_zero, hf]
    · simp [hz]

/-- The radius and the error bound are shared by all perturbation orders.
No solution or analyticity of the solution is part of the hypotheses. -/
def Converges (F : X → Y) (f : Y) : Prop :=
  ∃ (M : X ≃L[ℝ] Y) (P : Series X) (L r : ℝ),
    M.toContinuousLinearMap = fderiv ℝ F 0 ∧
    HasFPowerSeriesAt (fun z => z - M.symm (F z)) P 0 ∧
    0 < L ∧ (∀ k, 2 ≤ k → ‖P k‖ ≤ L ^ (k - 1)) ∧
    0 < r ∧ r = 1 / (6 * L * (1 + ‖M.symm f‖)) ∧
    let x := coeff P (M.symm f)
    ∀ t : ℝ, |t| < r →
      Summable (fun n => ‖t ^ n • x n‖) ∧ F (value x t) = t • f ∧
      ∀ N, ‖value x t - trunc x t N‖ ≤ (|t| / r) ^ (N + 1) * (1 / (4 * L))

omit [CompleteSpace Y] in
theorem converge {F : X → Y} (f : Y) (ha : AnalyticAt ℝ F 0) (hf : F 0 = 0)
    (T : X ≃L[ℝ] Y) (hc : IsCompactOperator (T.toContinuousLinearMap - fderiv ℝ F 0))
    (hz : ∀ z, fderiv ℝ F 0 z = 0 → z = 0) : Converges F f := by
  obtain ⟨M, hM⟩ := linear_inverse _ T hc hz
  obtain ⟨P, hp, hs⟩ := remainder ha hf M hM
  obtain ⟨d, hd, hsum⟩ := Metric.eventually_nhds_iff.mp hs
  obtain ⟨L, hL, hLd, hP⟩ := geometric hp hd
  let r := 1 / (6 * L * (1 + ‖M.symm f‖))
  have hr : 0 < r := by unfold r; positivity
  have he : r * ‖M.symm f‖ ≤ 1 / (6 * L) := by
    unfold r
    field_simp
    linarith
  refine ⟨M, P, L, r, hM, hp, hL, hP, hr, rfl, ?_⟩
  intro x t ht
  obtain ⟨ha', hu, _, heq, herr⟩ := all_orders P (M.symm f) hL hP hr he ht
  refine ⟨ha', ?_, herr⟩
  have hn : dist (value x t) 0 < d := by rw [dist_zero_right]; exact hu.trans_lt hLd
  have h' := (hsum hn).tsum_eq
  change value x t = t • M.symm f + ∑' k, force P (value x t) k at heq
  rw [h'] at heq
  apply M.symm.injective
  rw [map_smul]
  apply add_left_cancel (a := value x t - M.symm (F (value x t)))
  rw [sub_add_cancel, add_comm]
  exact heq

end RotationConvergence
