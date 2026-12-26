module
public import LeanSmallProblems.BlackHoles.RotationFloorReset

/-! # A strict moving comparison with a cumulative forcing margin
See notes/rotation-shoot.md for the radial hypotheses and analytic steps.
-/
@[expose] public section
noncomputable section
namespace RotationFloorGuard
open Set Real Finset

/-- k squared is controlled by the initial W loss, not by a derivative
in the shooting parameter. -/
theorem absorb {D η B k u V f c L : ℝ}
    (_pd : 0 ≤ D) (pe : 0 ≤ η) (pb : 0 ≤ B)
    (_pu : 0 ≤ u) (pv : 0 ≤ V) (pf : 1 ≤ f) (pl : B + 1 ≤ L)
    (ki : k ^ 2 ≤ B * (D + η)) (cost : c ≤ u * D + k ^ 2 * V - L * η * (1 + V + f)) :
    c ≤ (u + B * V) * D - η * (1 + f) := by
  have ff : 0 < f := by linarith
  nlinarith only [cost, mul_le_mul_of_nonneg_right ki pv, mul_le_mul_of_nonneg_right pl
      (show 0 ≤ η * (1 + V + f) by positivity),
    mul_nonneg pb (show 0 ≤ η * (1 + f) by positivity),
    mul_nonneg pe pv]

/-- Backward margin, with A the primitive of the one-sided expansion
bound and F the primitive of the chosen positive weight. -/
theorem margin {D A F d a f : ℝ → ℝ} {l r m K : ℝ}
    (lr : l < r) (pm : 0 ≤ m)
    (hd : ContinuousOn D (Icc l r)) (ha : ContinuousOn A (Icc l r))
    (hf : ContinuousOn F (Icc l r))
    (dd : ∀ t ∈ Ioo l r, HasDerivAt D (d t) t)
    (da : ∀ t ∈ Ioo l r, HasDerivAt A (a t) t)
    (df : ∀ t ∈ Ioo l r, HasDerivAt F (f t) t)
    (pf : ∀ t ∈ Ioo l r, 0 ≤ f t)
    (up : ∀ t ∈ Ioo l r, A t ≤ K)
    (ineq : ∀ t ∈ Ioo l r, d t ≤ a t * D t - m * f t)
    (init : A l = 0) (last : 0 ≤ D r) :
    exp (-K) * m * (F r - F l) ≤ D l := by
  obtain ⟨x, hx, eq⟩ := exists_hasDerivAt_eq_slope
    (fun t => exp (-A t) * D t + exp (-K) * m * F t)
    (fun t => exp (-A t) * (-a t) * D t + exp (-A t) * d t + exp (-K) * m * f t)
    lr (((Real.continuous_exp.comp_continuousOn ha.neg).mul hd).add (continuousOn_const.mul hf))
    (fun t h => ((((da t h).neg.exp).mul (dd t h))).add ((df t h).const_mul _))
  have e := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg (up x hx)))
    (mul_nonneg pm (pf x hx))
  have q : exp (-A x) * (-a x) * D x + exp (-A x) * d x + exp (-K) * m * f x ≤ 0 := by
    nlinarith only [e, mul_le_mul_of_nonneg_left (ineq x hx) (exp_pos (-A x)).le]
  rw [eq, div_le_iff₀ (sub_pos.mpr lr), init, neg_zero, exp_zero] at q
  linarith [mul_nonneg (exp_pos (-A r)).le last]

theorem velocity {p c m Y W J : ℝ} (pc : 0 < c) (pp : 0 < p) (pm : 0 < m)
    (pj : 0 < J) (lo : c ≤ Y + W) (sep : m * J ≤ Y - W)
    (shell : Y ^ 2 - W ^ 2 ≤ p ^ 2) :
    √(c * m * J) ≤ p := by
  apply (sqrt_le_iff).2
  refine ⟨pp.le, ?_⟩
  nlinarith only [shell, mul_le_mul lo sep (by positivity) (by linarith)]

end RotationFloorGuard
