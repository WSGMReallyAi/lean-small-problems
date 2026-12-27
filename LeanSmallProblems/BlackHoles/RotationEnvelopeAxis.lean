module
public import LeanSmallProblems.BlackHoles.RotationWorkScale

/-! # Two estimates for normalized potentials on the ordinary axis

R = |F|²/(1+|F|²), b = log(1+|F|²)/2. A finite integral of R
enforces the axis trace. No bound on the number of rows enters these estimates.
-/
@[expose] public section
noncomputable section
namespace RotationEnvelopeAxis

/-- The error in the derivative of b is estimated using the angular energy.
The normalized twist coordinate has twice the radial drift. -/
theorem drift {R z y db err H K : ℝ}
    (hr : 0 ≤ R) (hy : 1 / 2 ≤ y) (hk : 0 ≤ K) (hh : 0 ≤ H)
    (hd : db = y * (R + z ^ 2) + err) (he : err ^ 2 ≤ K * R * H) :
    R / 4 ≤ db + K * H := by
  have h : -err ≤ R / 4 + K * H := by
    by_contra! h
    have h₀ : 0 ≤ R / 4 + K * H := by positivity
    nlinarith only [sq_nonneg (R / 4 - K * H), he,
      mul_self_lt_mul_self h₀ h]
  nlinarith only [hd, h, mul_le_mul_of_nonneg_right hy (show 0 ≤ R + z ^ 2 by positivity),
    sq_nonneg z]

/-- The integrated one-sided drift controls the whole tail as well as
the logarithmic displacement at its finite end. -/
theorem tail {I b K H : ℝ} (hi : 0 ≤ I) (hb : 0 ≤ b)
    (hd : I / 4 ≤ -b + K * H) : I ≤ 4 * K * H ∧ b ≤ K * H := by
  constructor <;> linarith

/-- The Heisenberg dilation preserves the horizontal cancellation.
Here c is the potential relative to the axis, p the magnetic potential. -/
theorem dilation (a da c dc p Y dY : ℝ) :
    (2*a*da*Y + a ^ 2*dY) - 4*(a*p)*(da*c + a*dc) =
    a ^ 2*(dY - 4*p*dc) + 2*a*da*(Y - 2*p*c) := by ring

/-- Cost of the twist cut after raising the logarithmic metric coordinate.
|z| is bounded by the norm n of the normalized potential and |v| by n². -/
theorem cut_cost {n z v : ℝ} (hz : z ^ 2 ≤ n ^ 2) (hv : v ^ 2 ≤ n ^ 4) :
    ((z-v) / (1+n ^ 2))^2 ≤ 2 * (n ^ 2 / (1+n ^ 2)) := by
  have hp : 0 < 1 + n ^ 2 := by positivity
  rw [div_pow, ← mul_div_assoc]
  field_simp
  nlinarith only [hz, hv, sq_nonneg (z+v)]

end RotationEnvelopeAxis
