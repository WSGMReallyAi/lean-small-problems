module
public import LeanSmallProblems.BlackHoles.RotationBarrier
public import LeanSmallProblems.BlackHoles.RotationCoupling
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Uniform control near the balanced locus
The first argument of F is the charge vector. The second is an independent
scalar forcing. Once the response to this forcing vanishes to second order
in charge, the estimate retains a factor of the full imbalance, even for
directions arbitrarily close to the balanced locus.
-/
@[expose] public section
noncomputable section
namespace RotationRemainder
open Filter Topology Metric

variable {X E B V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A uniform quadratic estimate at all nearby double zeros. -/
theorem quadratic (G : X → V) (ha : AnalyticAt ℝ G 0) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ x y : X, ‖x‖ < r → ‖y - x‖ < r →
      G x = 0 → fderiv ℝ G x = 0 → ‖G y‖ ≤ C * ‖y - x‖ ^ 2 := by
  obtain ⟨C, s, hs, hc⟩ := ha.fderiv.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨R, hR, hb⟩ := Metric.eventually_nhds_iff_ball.mp
    (ha.eventually_analyticAt.and (show ∀ᶠ z in 𝓝 (0 : X), z ∈ s from hs))
  refine ⟨C, R / 2, C.coe_nonneg, half_pos hR, ?_⟩
  intro x y hx hy h0 h1
  let t := closedBall x ‖y - x‖
  have ht (z : X) (hz : z ∈ t) : AnalyticAt ℝ G z ∧ z ∈ s := by
    apply hb
    rw [mem_ball, dist_zero_right]
    have h : dist z x ≤ ‖y - x‖ := hz
    rw [dist_eq_norm] at h
    linarith [norm_sub_norm_le z x]
  have hx' : x ∈ t := mem_closedBall_self (norm_nonneg _)
  have hy' : y ∈ t := by simp [t, mem_closedBall, dist_eq_norm]
  have hbd (z : X) (hz : z ∈ t) : ‖fderiv ℝ G z‖ ≤ (C : ℝ) * ‖y - x‖ := by
    have h := hc.norm_sub_le (ht z hz).2 (ht x hx').2
    rw [h1, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) C.coe_nonneg)
  have h := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (ht z hz).1.differentiableAt) hbd hx' hy'
  rwa [h0, sub_zero, mul_assoc, ← sq] at h

def response (F : E × B → V) (z : E × B) : B →L[ℝ] V :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ E B)

theorem uniform (F : E × B → V) (ha : AnalyticAt ℝ F 0)
    (hf : ∀ᶠ b in 𝓝 (0 : B), response F (0, b) = 0 ∧ fderiv ℝ (response F) (0, b) = 0) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ (q : E) (b : B), ‖q‖ < r → ‖b‖ < r →
      ‖F (q, b) - F (q, 0)‖ ≤ C * ‖q‖ ^ 2 * ‖b‖ := by
  let L : ((E × B) →L[ℝ] V) →L[ℝ] (B →L[ℝ] V) := (ContinuousLinearMap.inr ℝ E B).precomp V
  have hg : AnalyticAt ℝ (response F) 0 :=
    (L.analyticAt _).comp ha.fderiv
  obtain ⟨C, r, hC, hr, hG⟩ := quadratic (response F) hg
  obtain ⟨d, hd, hD⟩ := Metric.eventually_nhds_iff_ball.mp ha.eventually_analyticAt
  obtain ⟨e, he, hE⟩ := Metric.eventually_nhds_iff_ball.mp hf
  let R := min r (min d e)
  have hR : 0 < R := by unfold R; positivity
  refine ⟨C, R, hC, hR, ?_⟩
  intro q b hq hb
  have h1 : R ≤ r := min_le_left _ _
  have h2 : R ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : R ≤ e := (min_le_right _ _).trans (min_le_right _ _)
  have hd' (w : B) (hw : w ∈ ball (0 : B) R) :
      HasFDerivAt (fun t => F (q, t)) (response F (q, w)) w := by
    rw [mem_ball, dist_zero_right] at hw
    have h : (q, w) ∈ ball (0 : E × B) d := by
      rw [mem_ball, dist_zero_right, Prod.norm_def]
      exact (max_lt hq hw).trans_le h2
    have hu : HasFDerivAt (fun t : B => (q, t)) (ContinuousLinearMap.inr ℝ E B) w :=
      (hasFDerivAt_const q w).prodMk (hasFDerivAt_id (𝕜 := ℝ) w)
    exact (hD _ h).differentiableAt.hasFDerivAt.comp w hu
  have hbd (w : B) (hw : w ∈ ball (0 : B) R) : ‖response F (q, w)‖ ≤ C * ‖q‖ ^ 2 := by
    obtain ⟨h0, h1'⟩ := hE w (ball_subset_ball h3 hw)
    rw [mem_ball, dist_zero_right] at hw
    have h := hG (0, w) (q, w) (by simpa [Prod.norm_def] using hw.trans_le h1)
      (by simpa [Prod.norm_def] using hq.trans_le h1) h0 h1'
    simpa [Prod.norm_def] using h
  have h := (convex_ball (0 : B) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w hw => (hd' w hw).hasFDerivWithinAt) hbd (mem_ball_self hR)
    (show b ∈ ball (0 : B) R by rwa [mem_ball, dist_zero_right])
  simpa only [sub_zero] using h

end RotationRemainder
