module
public import LeanSmallProblems.BlackHoles.RotationFloorReset

/-! # Recovering the common exponential weight before an area cut
See notes/rotation-chord.md for the radial hypotheses and analytic steps.
-/
@[expose] public section
noncomputable section
namespace RotationFloorAnchor
open Set Real Finset

/-- Product form of the integral Schwarz inequality on a unit interval. -/
theorem unitLength {f g u v : ℝ → ℝ} {a c : ℝ} (pc : 0 < c)
    (cf : ContinuousOn f (Icc a (a + 1))) (cg : ContinuousOn g (Icc a (a + 1)))
    (df : ∀ x ∈ Ioo a (a + 1), HasDerivAt f (u x) x)
    (dg : ∀ x ∈ Ioo a (a + 1), HasDerivAt g (v x) x)
    (pv : ∀ x ∈ Ioo a (a + 1), 0 < v x)
    (h : ∀ x ∈ Ioo a (a + 1), c ≤ u x * v x) :
    c ≤ (f (a + 1) - f a) * (g (a + 1) - g a) := by
  let d := g (a + 1) - g a
  obtain ⟨x, hx, eq⟩ := exists_hasDerivAt_eq_slope
    (fun y => d ^ 2 * f y + c * g y) (fun y => d ^ 2 * u y + c * v y)
    (show a < a + 1 by linarith)
    ((continuousOn_const.mul cf).add (continuousOn_const.mul cg))
    (fun y hy => ((df y hy).const_mul _).add ((dg y hy).const_mul _))
  have bd : 2 * c * d ≤ d ^ 2 * u x + c * v x := by
    apply le_of_mul_le_mul_right _ (pv x hx)
    nlinarith only [mul_le_mul_of_nonneg_left (h x hx) (sq_nonneg d),
      mul_nonneg pc.le (sq_nonneg (d - v x))]
  have pd : 0 < d := by
    obtain ⟨y, hy, k⟩ := exists_hasDerivAt_eq_slope g v (show a < a + 1 by linarith) cg dg
    simpa [d, k] using pv y hy
  rw [eq, add_sub_cancel_left, div_one] at bd
  apply le_of_mul_le_mul_left _ pd
  unfold d at *
  linarith

theorem radial {v t w : ℝ} (pv : 0 < v) (pw : 0 < w) :
    1 / (2 * w) ≤ exp t / (w * v) * (exp (-t) * ((1 + v ^ 2) / (2 * v))) := by
  rw [exp_neg]
  field_simp
  linarith

theorem lapse {p y B : ℝ} (pp : 0 < p) (py : 0 < y) :
    (y * p / 4) * (B / (p * y ^ 2)) = B / y / 4 := by
  field_simp

/-- First unit interval on the limiting orbit. -/
theorem first {y y₀ w a b : ℝ} (pw : 0 < w) (py : 0 ≤ y₀) (ly : y₀ ≤ y)
    (h : 1 / (2 * w) ≤ (y - y₀) * (exp (-a) - exp (-b))) :
    exp a / (2 * w) ≤ y := by
  have m := h.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (exp_pos (-b)).le) (sub_nonneg.mpr ly))
  rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)] at m
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg py pw.le]

/-- Second unit interval, on any later shot which reaches the cut. -/
theorem second {A a y z U : ℝ} (pa : 0 ≤ a) (la : a ≤ A) (py : 0 < y) (pz : 0 < z)
    (h : U / 8 ≤ (A - a) * (1 / y - 1 / z)) :
    U * y / 8 ≤ A := by
  have m := h.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (show 0 ≤ 1 / z by positivity)) (sub_nonneg.mpr la))
  rw [← mul_div_assoc, mul_one, le_div_iff₀ py] at m
  linarith

/-- A record height one unit beyond the anchor. -/
theorem height {H U q : ℝ} (hu : 0 ≤ U) (pq : q ≤ 2 * U)
    (s : (2 * H) ^ 2 ≤ U ^ 2 + q ^ 2) (p : 0 ≤ q) :
    H ≤ 2 * U := by
  nlinarith

end RotationFloorAnchor
