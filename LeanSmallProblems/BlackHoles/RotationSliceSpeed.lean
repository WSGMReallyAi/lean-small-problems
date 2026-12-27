module
public import LeanSmallProblems.BlackHoles.RotationVectorBridge

/-! # Angular arclength and the axial energy defect -/
@[expose] public section
noncomputable section
namespace RotationSliceSpeed
open Real MeasureTheory

/-- Cancellation of the angular energy in the scalar replacement argument. -/
theorem competitor {R d F A D h V : ℝ} (hr : 0 < R)
    (he : A = d + F - 2) (hp : V ≤ D / 2) (hh : h = R / 3 * (D + V))
    (hc : R * d ≤ R * (A + 2) + (h - R * D)) : D ≤ 2 * F := by
  apply (mul_le_mul_iff_right₀ hr).mp
  rw [he, hh] at hc
  linarith only [hc, mul_le_mul_of_nonneg_left hp hr.le]

theorem tanhDeriv (x : ℝ) : HasDerivAt Real.tanh (1 - tanh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (cosh_pos x).ne'
  have f : Real.tanh = fun t => sinh t / cosh t := funext tanh_eq_sinh_div_cosh
  rw [f]
  convert h using 1
  field_simp [(cosh_pos x).ne']

theorem integralLower (v R : ℝ) (hr : 0 ≤ R) :
    R * (v - 1) ^ 2 ≤ 2 * (∫ t in (0 : ℝ)..R, (v * tanh t - 1) ^ 2) + 2 * v ^ 2 := by
  have ht : Continuous Real.tanh := continuous_iff_continuousAt.mpr
    fun x => (tanhDeriv x).continuousAt
  have h₁ : IntervalIntegrable (fun t => (v * tanh t - 1) ^ 2) volume 0 R :=
    (show Continuous _ from
      ((continuous_const.mul ht).sub continuous_const).pow 2).intervalIntegrable ..
  have h₂ : IntervalIntegrable (fun t => 1 - tanh t ^ 2) volume 0 R :=
    (continuous_const.sub (ht.pow 2)).intervalIntegrable ..
  have h := intervalIntegral.integral_mono_on (μ := volume) hr
    (intervalIntegrable_const (c := (v - 1) ^ 2))
    ((h₁.const_mul 2).add (h₂.const_mul (2 * v ^ 2))) (by
      intro x hx
      have hx' : 0 ≤ tanh x :=
        (tanh_eq_sinh_div_cosh x).symm ▸ div_nonneg (sinh_nonneg_iff.mpr hx.1) (cosh_pos _).le
      have u := mul_nonneg (sq_nonneg v) (mul_nonneg hx' (sub_nonneg.mpr (tanh_lt_one x).le))
      linarith only [u, sq_nonneg (2 * v * tanh x - v - 1)])
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add
    (h₁.const_mul _) (h₂.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => tanhDeriv x) h₂,
    Real.tanh_zero, sub_zero, sub_zero, smul_eq_mul] at h
  linarith only [h, mul_le_mul_of_nonneg_left (tanh_lt_one R).le (sq_nonneg v)]

/-- Even a uniform bound on the positive half of the meridian suffices. -/
theorem unitSpeed (v M : ℝ)
    (h : ∀ R : ℝ, 0 ≤ R → (∫ t in (0 : ℝ)..R, (v * tanh t - 1) ^ 2) ≤ M) :
    v = 1 := by
  by_contra hv
  have hM : 0 ≤ M := by simpa using h 0 le_rfl
  have hpos : 0 < (v - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hv)
  let R := (2 * M + 2 * v ^ 2 + 1) / (v - 1) ^ 2
  have hr : 0 ≤ R := by unfold R; positivity
  have he : R * (v - 1) ^ 2 = 2 * M + 2 * v ^ 2 + 1 := div_mul_cancel₀ _ hpos.ne'
  linarith only [he, integralLower v R hr, h R hr]

theorem noAxialDefect (v M b : ℝ)
    (h : ∀ R : ℝ, 0 ≤ R → (∫ t in (0 : ℝ)..R, (v * tanh t - 1) ^ 2) ≤ M)
    (he : 2 * b = 1 - v ^ 2) : b = 0 := by
  rw [unitSpeed v M h] at he
  linarith

end RotationSliceSpeed
