module
public import LeanSmallProblems.BlackHoles.RotationBranch
public import LeanSmallProblems.BlackHoles.RotationDilation

/-! # One analytic response, a common radius for all finite sets of charges -/
@[expose] public section
noncomputable section
namespace RotationUniformResponse
open RotationRowLimit

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem local_bounds {F : P → E} (ha : AnalyticAt ℝ F 0) :
    ∃ R B L : ℝ, 0 < R ∧ 0 < B ∧ 0 < L ∧
      (∀ x, ‖x‖ ≤ R → ‖F x‖ ≤ B) ∧
      (∀ x, ‖x‖ ≤ R → ∀ y, ‖y‖ ≤ R → ‖F x - F y‖ ≤ L * ‖x - y‖) := by
  obtain ⟨K, s, hs, hk⟩ := ha.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨R, hr, hR⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  have mem (x : P) (hx : ‖x‖ ≤ R) : x ∈ s := hR (by simpa using hx)
  have lip (x : P) (hx : ‖x‖ ≤ R) (y : P) (hy : ‖y‖ ≤ R) :
      ‖F x - F y‖ ≤ (K + 1 : ℝ) * ‖x - y‖ := by
    have h := hk.dist_le_mul x (mem x hx) y (mem y hy)
    rw [dist_eq_norm, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  refine ⟨R, (K + 1 : ℝ) * R + ‖F 0‖, K + 1, hr, by positivity, by positivity, ?_, lip⟩
  intro x hx
  have h := lip x hx 0 (by simpa using hr.le)
  rw [sub_zero] at h
  exact (norm_le_norm_sub_add (F x) (F 0)).trans
    (add_le_add_left (h.trans (mul_le_mul_of_nonneg_left hx (by positivity))) _)

variable {I : Type*} [Fintype I]

def sample (p : P) (x : Option I → E) (i : I) := (p, x none, x (some i))

omit [NormedSpace ℝ E] [NormedSpace ℝ P] in
theorem sample_bound (p : P) (x : Option I → E) (i : I) :
    ‖sample p x i‖ ≤ max ‖p‖ ‖x‖ := by
  simp only [sample, Prod.norm_def]
  exact max_le_max le_rfl (max_le (norm_le_pi_norm x _) (norm_le_pi_norm x _))

omit [NormedSpace ℝ E] [NormedSpace ℝ P] in
theorem sample_diff (p : P) (x y : Option I → E) (i : I) :
    ‖sample p x i - sample p y i‖ ≤ ‖x - y‖ := by
  have h := sample_bound (0 : P) (x - y) i
  rw [norm_zero, max_eq_right (norm_nonneg _)] at h
  simpa only [sample, Prod.mk_sub_mk, sub_self, Pi.sub_apply] using h

/-- The two radii are chosen before the label type, matrix or input parameter. -/
theorem uniform [CompleteSpace E] {F : P × E × E → E} (ha : AnalyticAt ℝ F 0)
    {cap : ℝ} (hcap : 0 < cap) :
    ∃ R ε : ℝ, 0 < R ∧ 0 < ε ∧ ε ≤ R ∧ R ≤ cap ∧
      ∀ (A : Type) [Fintype A] (K : Option A → A → ℝ) (p : P),
        Rows K ε → ‖p‖ ≤ ε →
        ∃! x : Option A → E, ‖x‖ ≤ R ∧
          mix K (fun i => F (sample p x i)) = x := by
  obtain ⟨r, B, L, h, hb, hl, bound, lip⟩ := local_bounds ha
  let R := min r cap
  have hr : 0 < R := lt_min h hcap
  let ε := min R (min (R / B) (1 / (2 * L)))
  have he : 0 < ε := by unfold ε; positivity
  have hR : ε ≤ R := min_le_left ..
  have hB : ε * B ≤ R := (le_div_iff₀ hb).mp
    ((min_le_right ..).trans (min_le_left ..))
  have hL : ε * (2 * L) ≤ 1 := (le_div_iff₀ (by positivity)).mp
    ((min_le_right ..).trans (min_le_right ..))
  refine ⟨R, ε, hr, he, hR, min_le_right .., ?_⟩
  intro A _ K p hk hp
  have mem (x : Option A → E) (hx : ‖x‖ ≤ R) (i : A) :
      ‖sample p x i‖ ≤ r :=
    (sample_bound p x i).trans ((max_le (hp.trans hR) hx).trans (min_le_left ..))
  apply solve he.le hl.le hb.le hr.le hk hB (by linarith)
    (fun x i => F (sample p x i))
  · exact fun x hx i => bound _ (mem x hx i)
  · intro x hx y hy i
    exact (lip _ (mem x hx i) _ (mem y hy i)).trans
      (mul_le_mul_of_nonneg_left (sample_diff p x y i) hl.le)

end RotationUniformResponse
