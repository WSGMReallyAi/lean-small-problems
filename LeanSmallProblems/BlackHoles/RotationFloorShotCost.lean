module
public import LeanSmallProblems.BlackHoles.RotationFloorReset

/-! # A derivative-free nonextremal test and reset limits
See notes/rotation-chord.md for the radial hypotheses and analytic steps.
-/
@[expose] public section
noncomputable section
namespace RotationFloorShotCost
open Set Real Finset

/-- The derivatives are in scalar distance. k = hB. -/
theorem shooting {u U p P k : ℝ} (pp : 0 < p) (pk : 0 < k)
    (shell : u ^ 2 + p ^ 2 = k ^ 2 + U ^ 2 + P ^ 2) :
    4 * p * k *
      ((((k ^ 2 - p ^ 2) / (2 * p) + P / 2) * k - (u - U) * (k * u / (2 * p))) /
        k ^ 2) =
    k ^ 2 - (u - U) ^ 2 - (P - p) ^ 2 := by
  field_simp
  linarith

/-- A shot starting at z ≥ 2 must spend a full unit before reaching z=1. -/
theorem firstDrop {z f : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (start : 2 ≤ z 0) (stop : z t = 1)
    (cont : ContinuousOn z (Icc 0 t))
    (df : ∀ s ∈ Ioo 0 t, HasDerivAt z (-f s) s) :
    ∃ s ∈ Ioo 0 t, 1 ≤ f s * t := by
  obtain ⟨s, hs, eq⟩ := exists_hasDerivAt_eq_slope z (fun x => -f x) ht cont df
  rw [sub_zero, eq_div_iff ht.ne'] at eq
  exact ⟨s, hs, by linarith⟩

theorem resetLimit {U R B A a g : ℝ} (pu : 0 < U) (pr : 0 < R)
    (pa : 0 < a) (ua : a < 1) (ratio : U = 2 * R * a)
    (lapse : A = (1 - a) * B) (trial : 4 * R * A * g ≤ (2 * R - U) ^ 2) :
    B / U * g ≤ (1 - a) / (2 * a) := by
  rw [div_mul_eq_mul_div, div_le_div_iff₀ pu (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 2 * R * (1 - a) by
    have := sub_pos.mpr ua
    positivity)
  rw [ratio, lapse] at trial
  rw [ratio]
  nlinarith only [mul_le_mul_of_nonneg_right trial pa.le]

/-- The exponential segment has an explicit first integral.
theta is the angle in excess of pi/4. -/
theorem exponentialAngle {s c : ℝ} (ps : 0 < s) (lt : s < c) :
    (c / s - 1) * (s / (c - s)) = 1 := by
  have := sub_pos.mpr lt
  field_simp

/-- For a shallow dip the ideal reset ceiling can exceed even the
unattenuated relative excess. -/
theorem shallow {d : ℝ} (hd : 0 ≤ d) (ud : d ≤ 1 / 8) :
    d ≤ (1 + d) ^ 2 / 8 := by nlinarith

end RotationFloorShotCost
