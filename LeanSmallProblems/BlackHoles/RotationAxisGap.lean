module
public import LeanSmallProblems.BlackHoles.RotationRodDecay
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # A single angular estimate for the two singular Weyl models -/
@[expose] public section
noncomputable section
namespace RotationAxisGap
open Real MeasureTheory Set Filter Topology

def drift (a t : ℝ) := 1 - a - a * tanh t

theorem rate (a t : ℝ) :
    HasDerivAt (drift a) (-a * (cosh t ^ 2)⁻¹) t := by
  have h := (hasDerivAt_sinh t).div (hasDerivAt_cosh t) (cosh_pos t).ne'
  have h1 : HasDerivAt tanh ((cosh t ^ 2)⁻¹) t := by
    simp only [funext tanh_eq_sinh_div_cosh]
    convert h using 1
    rw [← sq, ← sq, cosh_sq_sub_sinh_sq, one_div]
  convert (h1.const_mul a).const_sub (1 - a) using 1 <;> first | rfl | ring

def plus (a m : ℝ) (p v : ℝ → ℝ) (t : ℝ) := (v t + m * drift a t * p t) ^ 2
def correction (a m : ℝ) (p : ℝ → ℝ) (t : ℝ) := 2 * m * drift a t * p t ^ 2
def mass (p : ℝ → ℝ) (t : ℝ) := (cosh t ^ 2)⁻¹ * p t ^ 2

theorem split {p v : ℝ → ℝ} {t : ℝ} (a m : ℝ) (hp : HasDerivAt p (v t) t) :
    HasDerivAt (correction a m p)
      (plus a m p v t - plus a (-m) p v t - 2 * m * a * mass p t) t := by
  convert ((rate a t).const_mul (2 * m)).mul (hp.pow 2) using 1 <;>
    first | rfl | (simp only [plus, mass, Pi.pow_apply]; ring)

theorem interval {p v : ℝ → ℝ} (a m l r : ℝ)
    (hp : ∀ t, HasDerivAt p (v t) t) (hv : Continuous v) :
    (∫ t in l..r, plus a m p v t) =
      (∫ t in l..r, plus a (-m) p v t) + 2 * m * a * (∫ t in l..r, mass p t) +
        (correction a m p r - correction a m p l) := by
  have hc : Continuous p := continuous_iff_continuousAt.mpr (fun t => (hp t).continuousAt)
  have hd : Continuous (drift a) :=
    continuous_iff_continuousAt.mpr (fun t => (rate a t).continuousAt)
  have hi (s : ℝ) : IntervalIntegrable (plus a s p v) volume l r := by
    unfold plus
    exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun t => 2 * m * a * mass p t) volume l r := by
    have hne : ∀ t : ℝ, cosh t ^ 2 ≠ 0 := fun t => by positivity
    unfold mass
    exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => split (p := p) (v := v) a m (hp t)) (((hi m).sub (hi (-m))).sub hj)
  rw [intervalIntegral.integral_sub ((hi m).sub (hi (-m))) hj,
    intervalIntegral.integral_sub (hi m) (hi (-m)), intervalIntegral.integral_const_mul] at h
  linarith

theorem gap {p v : ℝ → ℝ} {a m A B : ℝ}
    (hp : ∀ t, HasDerivAt p (v t) t) (hv : Continuous v)
    (he : Tendsto (fun r => ∫ t in -r..r, plus a m p v t) atTop (𝓝 A))
    (hb : Tendsto (fun r => ∫ t in -r..r, mass p t) atTop (𝓝 B))
    (hz : Tendsto (fun r => correction a m p r - correction a m p (-r)) atTop (𝓝 0)) :
    2 * m * a * B ≤ A := by
  have hh := (hb.const_mul (2 * m * a)).add hz
  rw [add_zero] at hh
  apply le_of_tendsto_of_tendsto hh he
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  rw [interval a m (-r) r hp hv]
  have h : 0 ≤ ∫ t in -r..r, plus a (-m) p v t :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
  linarith

/-- Cellwise Cauchy and the angular gap give the same flux estimate at both ends. -/
theorem flux {D N B A E r : ℝ} (ha : 0 ≤ A) (hn : 0 ≤ N) (hr : 0 ≤ r)
    (hb : B ≤ A) (hc : E ^ 2 ≤ r ^ 2 * B * N) (he : A + N ≤ D) :
    2 * E ≤ r * D := by
  have h : 4 * E ^ 2 ≤ (r * (A + N)) ^ 2 := by
    nlinarith [sq_nonneg (r * (A - N)),
      mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ r ^ 2 * N)]
  nlinarith [mul_le_mul_of_nonneg_left he hr, mul_nonneg hr (add_nonneg ha hn)]

end RotationAxisGap
