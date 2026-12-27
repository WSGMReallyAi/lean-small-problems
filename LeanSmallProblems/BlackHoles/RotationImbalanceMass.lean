module
public import LeanSmallProblems.BlackHoles.RotationSeedCubic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Static ADM mass response to charge imbalance

At fixed total charge and non-extremality, the constraint is an ellipse.
Here T is the transverse projection of the initial velocity onto b with
‖b‖² = κ, and A = H M − (H − 1)c is the positive longitudinal speed.
All derivatives in this module are with respect to the imbalance.
-/
@[expose] public section
noncomputable section
namespace RotationImbalanceMass
open Filter Topology

/-- Differentiate the conserved constraint twice at a balanced solution.
Only local differentiability of both first derivatives at zero is needed. -/
theorem massResponse {M T dM dT : ℝ → ℝ} {H κ c z m₂ t₂ : ℝ}
    (hH : 0 < H) (hκ : 0 < κ) (hc : 0 < c) (hz : 0 < z)
    (hM : ∀ᶠ e in 𝓝 0, HasDerivAt M (dM e) e)
    (hT : ∀ᶠ e in 𝓝 0, HasDerivAt T (dT e) e)
    (hM₂ : HasDerivAt dM m₂ 0) (hT₂ : HasDerivAt dT t₂ 0)
    (hE : ∀ᶠ e in 𝓝 0, κ * (H * M e - (H - 1) * c) ^ 2 + H * (T e) ^ 2 = κ * (c * z) ^ 2)
    (hA₀ : H * M 0 - (H - 1) * c = c * z) (hT₀ : T 0 = 0) :
    dM 0 = 0 ∧ m₂ = -(dT 0) ^ 2 / (κ * c * z) := by
  let A := fun e => H * M e - (H - 1) * c
  have hA : ∀ᶠ e in 𝓝 0, HasDerivAt A (H * dM e) e := by
    filter_upwards [hM] with e he
    exact (he.const_mul H).sub_const _
  have de : ∀ᶠ e in 𝓝 0, κ * (A e * dM e) + T e * dT e = 0 := by
    filter_upwards [hA, hT, hE.eventually_nhds] with e ha ht he
    have hd := ((ha.mul ha).const_mul κ).add ((ht.mul ht).const_mul H)
    have hi := hd.unique ((hasDerivAt_const e (κ * (c * z) ^ 2)).congr_of_eventuallyEq
      (by filter_upwards [he] with y hy; simpa [A, sq] using hy))
    apply mul_left_cancel₀ (show (2:ℝ) * H ≠ 0 by positivity)
    linarith only [hi]
  have ha0 : A 0 = c * z := hA₀
  have dz := de.self_of_nhds
  rw [ha0, hT₀, zero_mul, add_zero] at dz
  have dm : dM 0 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp dz).resolve_left hκ.ne')).resolve_left (by positivity)
  have hd := ((hA.self_of_nhds.mul hM₂).const_mul κ).add (hT.self_of_nhds.mul hT₂)
  have hi := hd.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq de)
  rw [ha0, hT₀, dm] at hi
  refine ⟨dm, ?_⟩
  rw [eq_div_iff (by positivity)]
  linarith only [hi]

/-- Substitute the normalized Legendre logarithmic derivative p at z
in the transverse velocity. The balanced mass has negative curvature. -/
theorem legendreResponse {κ c z p u m₂ : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hz : 1 < z)
    (hp : p ≠ 0) (hu : u = -(c * (z ^ 2 - 1) * p) / 2)
    (hm : m₂ = -u ^ 2 / (κ * c * z)) :
    m₂ = -(c * (z ^ 2 - 1) ^ 2 * p ^ 2) / (4 * κ * z) ∧ m₂ < 0 := by
  have hz₀ : 0 < z := by linarith
  have hsq : 0 < z ^ 2 - 1 := by nlinarith
  have hn : u ≠ 0 := by rw [hu]; exact div_ne_zero (neg_ne_zero.mpr (by positivity)) (by norm_num)
  constructor
  · rw [hm, hu]
    field_simp
    ring
  · rw [hm]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)

end RotationImbalanceMass
