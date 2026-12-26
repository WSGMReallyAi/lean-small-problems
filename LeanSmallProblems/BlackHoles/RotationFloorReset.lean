module
public import LeanSmallProblems.BlackHoles.RotationFloorSeparation

/-! # A cut at the earlier horizon area
The area and mass units are chosen so that the initial shell height is 1.
The earlier endpoint is e. The cut scalar T on the later trajectory
can lie on either side of e. See notes/rotation-packing.md.
-/
@[expose] public section
noncomputable section
namespace RotationFloorReset
open Set Real

/-- The exact price of resetting the interior boundary on a zero orbit. -/
theorem price {g H u A v : ℝ} (ph : 0 < H) (pa : 0 < A)
    (metric : 4 * H * v = (2 * H - u) ^ 2)
    (trial : g ≤ v / A) :
    4 * H * A * g ≤ (2 * H - u) ^ 2 := by
  have a := (le_div_iff₀ pa).mp trial
  nlinarith only [metric, mul_le_mul_of_nonneg_left a ph.le]

/-- Before the earlier endpoint, a comparison of ratios at the two
ends of the remaining interval controls the cut lapse. -/
theorem remaining {H J u w z L : ℝ} (pj : 0 < J) (jh : J ≤ H)
    (pw : 2 * H ≤ w) (pu : 0 ≤ u) (pz : 2 * J ≤ z)
    (low : u ≤ 2 * H)
    (trans : (w - u) / (w + u) ≤ (2 * H - z) / (2 * H + z) * exp (-L)) :
    (2 * H - u) * exp L ≤ 4 * (H - J) := by
  have ph : 0 < H := pj.trans_le jh
  have l : (2 * H - u) / (4 * H) ≤ (w - u) / (w + u) := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr pw) pu]
  have r : (2 * H - z) / (2 * H + z) ≤ (H - J) / H := by
    rw [div_le_div_iff₀ (by linarith) ph]
    nlinarith [mul_nonneg (sub_nonneg.mpr jh) (show 0 ≤ z by linarith)]
  have t := l.trans (trans.trans (mul_le_mul_of_nonneg_right r (exp_pos _).le))
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)] at t
  field_simp at t
  linarith

/-- In log-area depth r the derivative of log A is (dT/dr)^2/4. -/
theorem depth {T F v : ℝ → ℝ} {r : ℝ} (pr : 0 < r)
    (ct : ContinuousOn T (Icc 0 r)) (cf : ContinuousOn F (Icc 0 r))
    (dt : ∀ x ∈ Ioo 0 r, HasDerivAt T (v x) x)
    (df : ∀ x ∈ Ioo 0 r, HasDerivAt F (v x ^ 2 / 4) x) (s : ℝ) :
    s * (T r - T 0) ≤ F r - F 0 + s ^ 2 * r := by
  obtain ⟨x, hx, eq⟩ := exists_hasDerivAt_eq_slope
    (fun y => F y - s * T y) (fun y => v y ^ 2 / 4 - s * v y) pr
    (cf.sub (continuousOn_const.mul ct))
    (fun y hy => (df y hy).sub ((dt y hy).const_mul _))
  have h : -s ^ 2 ≤ v x ^ 2 / 4 - s * v x := by nlinarith [sq_nonneg (v x - 2 * s)]
  rw [eq, le_div_iff₀ (by linarith : 0 < r - 0)] at h
  linarith

theorem redshift {s T H A : ℝ} (pa : 0 < A) (ph : 0 < H)
    (bound : s * (T - 2) ≤ log A + s ^ 2 * (-log H)) :
    H ^ (s ^ 2) * exp (s * T) ≤ A * exp (2 * s) := by
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul pa.ne' (by positivity),
    log_rpow ph, log_exp, log_exp]
  linarith

theorem joined {H J T e u s : ℝ} (jh : J ≤ H) (ps : 0 ≤ s) (us : s ≤ 2)
    (lo : 2 * J ≤ u) (hi : u ≤ 2 * H)
    (early : T < e → (2 * H - u) * exp (e - T) ≤ 4 * (H - J)) :
    (2 * H - u) * exp (s * e / 2) ≤ 4 * (H - J) * exp (s * T / 2) := by
  rcases lt_or_ge T e with h | h
  · have a := early h
    have b : s * e / 2 - s * T / 2 ≤ e - T := by nlinarith
    rw [← div_le_iff₀ (exp_pos _), mul_div_assoc, ← exp_sub]
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr b) (sub_nonneg.mpr hi)).trans a
  · exact mul_le_mul (by linarith) (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le
      (by linarith)

/-- Main two-endpoint estimate. For s = 1 the remaining height factor
is H. For s < 1 it can be summed by the concave power budget. -/
theorem pair {g H J u A T e s : ℝ} (ph : 0 < H) (jh : J ≤ H) (pg : 0 ≤ g)
    (pa : 0 < A) (ps : 0 ≤ s) (us : s ≤ 2) (lo : 2 * J ≤ u) (hi : u ≤ 2 * H)
    (cost : 4 * H * A * g ≤ (2 * H - u) ^ 2)
    (energy : s * (T - 2) ≤ log A + s ^ 2 * (-log H))
    (early : T < e → (2 * H - u) * exp (e - T) ≤ 4 * (H - J)) :
    H ^ ((1 + s ^ 2) / 2) * (exp (s * e / 2) * √g) ≤ 2 * exp s * (H - J) := by
  have z := joined jh ps us lo hi early
  have zz := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hi) (exp_pos _).le) z 2
  have exp2 (x : ℝ) : exp (s * x / 2) ^ 2 = exp (s * x) := by
    rw [← exp_natCast_mul]
    norm_num
    ring_nf
  rw [mul_pow, exp2, mul_pow, exp2] at zz
  have h := (mul_le_mul_of_nonneg_right cost (exp_pos (s * e)).le).trans zz
  have k := redshift pa ph energy
  apply (pow_le_pow_iff_left₀ (by positivity) (by have := sub_nonneg.mpr jh; positivity)
    (show (2 : ℕ) ≠ 0 by decide)).mp
  have p : (H ^ ((1 + s ^ 2) / 2)) ^ 2 = H * H ^ (s ^ 2) := by
    rw [← rpow_mul_natCast ph.le, show (1 + s ^ 2) / 2 * ((2 : ℕ) : ℝ) = 1 + s ^ 2 by
      norm_num, rpow_add ph, rpow_one]
  rw [mul_pow, p, mul_pow, exp2, sq_sqrt pg, mul_pow, mul_pow,
    ← exp_natCast_mul, Nat.cast_ofNat]
  apply le_of_mul_le_mul_left _ pa
  nlinarith only [mul_le_mul_of_nonneg_right h (rpow_nonneg ph.le (s ^ 2)),
    mul_le_mul_of_nonneg_left k (sq_nonneg (H - J))]

end RotationFloorReset
