module
public import LeanSmallProblems.BlackHoles.RotationScalar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # A moving complex pole for the stationary Kerr–Newman scalar equation -/
@[expose] public section
noncomputable section
namespace RotationPole
open Filter Topology Set MeasureTheory

def pole (l c x y : ℂ) := (x + l + c * y)⁻¹

def op (d : ℂ) (f : ℂ → ℂ → ℂ) (x y : ℂ) :=
  deriv (fun r => (r ^ 2 - d ^ 2) * deriv (fun u => f u y) r) x +
  deriv (fun s => (1 - s ^ 2) * deriv (f x) s) y

variable {x y l c d b : ℂ}

theorem dx (h : x + l + c * y ≠ 0) :
    HasDerivAt (fun u => pole l c u y) (-1 / (x + l + c * y) ^ 2) x :=
  (((hasDerivAt_id' x).add_const l).add_const (c * y)).fun_inv h

theorem dy (h : x + l + c * y ≠ 0) :
    HasDerivAt (pole l c x) (-c / (x + l + c * y) ^ 2) y := by
  simpa only [mul_one] using!
    (((hasDerivAt_id' y).const_mul c).const_add (x + l)).fun_inv h

theorem equation (d : ℂ) (h : x + l + c * y ≠ 0) :
    op d (pole l c) x y =
      2 * (-l * (x - c * y) - d ^ 2 + c ^ 2) / (x + l + c * y) ^ 3 := by
  have hx := ((hasDerivAt_id' x).add_const l).add_const (c * y)
  have hy := ((hasDerivAt_id' y).const_mul c).const_add (x + l)
  have rx := (((hasDerivAt_id' x).pow 2).sub_const (d ^ 2)).mul
    ((hasDerivAt_const x (-1 : ℂ)).div (hx.pow 2) (pow_ne_zero 2 h))
  have ry := (((hasDerivAt_id' y).pow 2).const_sub 1).mul
    ((hasDerivAt_const y (-c)).div (hy.pow 2) (pow_ne_zero 2 h))
  have ex : (fun r => (r ^ 2 - d ^ 2) * deriv (fun u => pole l c u y) r) =ᶠ[𝓝 x]
      (fun r => (r ^ 2 - d ^ 2) * (-1 / (r + l + c * y) ^ 2)) := by
    filter_upwards [hx.continuousAt.eventually_ne h] with r hr
    exact congrArg ((r ^ 2 - d ^ 2) * ·) (dx hr).deriv
  have ey : (fun s => (1 - s ^ 2) * deriv (pole l c x) s) =ᶠ[𝓝 y]
      (fun s => (1 - s ^ 2) * (-c / (x + l + c * s) ^ 2)) := by
    filter_upwards [hy.continuousAt.eventually_ne h] with s hs
    exact congrArg ((1 - s ^ 2) * ·) (dy hs).deriv
  unfold op
  rw [ex.deriv_eq, ey.deriv_eq]
  exact (congrArg₂ (· + ·) rx.deriv ry.deriv).trans (by
    simp only [Pi.div_apply, Pi.pow_apply]
    field_simp
    ring)

def flux (x y b : ℂ) (L : ℝ → ℂ) (t : ℝ) :=
  (-2 : ℂ) * t / (x + L t + b * t * y) ^ 2

theorem transport {t : ℝ} {L : ℝ → ℂ} {v : ℂ} (hl : HasDerivAt L v t)
    (hn : L t ≠ 0) (hz : x + L t + b * t * y ≠ 0)
    (hv : 2 * t * L t * v = L t ^ 2 - d ^ 2 + (b * t) ^ 2) :
    HasDerivAt (flux x y b L) (op d (pole (L t) (b * t)) x y / L t) t := by
  have ht : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' t).ofReal_comp
  have hd := (hl.const_add x).add ((ht.const_mul b).mul_const y)
  have hh := (ht.const_mul (-2)).div (hd.pow 2) (pow_ne_zero 2 hz)
  rw [equation d hz]
  convert hh using 1 <;> try rfl
  simp only [Pi.pow_apply, Pi.add_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  linear_combination -hv

theorem collapse {L V : ℝ → ℂ}
    (hl : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt L (V t) t)
    (hn : ∀ t ∈ uIcc (0 : ℝ) 1, L t ≠ 0)
    (hz : ∀ t ∈ uIcc (0 : ℝ) 1, x + L t + b * t * y ≠ 0)
    (hv : ∀ t ∈ uIcc (0 : ℝ) 1, 2 * t * L t * V t = L t ^ 2 - d ^ 2 + (b * t) ^ 2)
    (hi : IntervalIntegrable (fun t : ℝ => op d (pole (L t) (b * t)) x y / L t)
      volume 0 1) :
    (∫ t : ℝ in (0 : ℝ)..1, op d (pole (L t) (b * t)) x y / L t) =
      -2 / (x + L 1 + b * y) ^ 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => transport (hl t ht) (hn t ht) (hz t ht) (hv t ht)) hi]
  simp [flux]

theorem endpoint {k : ℝ} {M : ℝ → ℂ} (hM : M k ≠ 0)
    (hm : HasDerivAt M (1 / (2 * M k)) k) (hz : x + M k + b * y ≠ 0) :
    HasDerivAt (fun s => -2 / (x + M s + b * y) ^ 2)
      (2 / (M k * (x + M k + b * y) ^ 3)) k := by
  have h := (hasDerivAt_const k (-2 : ℂ)).div
    (((hm.const_add x).add_const (b * y)).pow 2) (pow_ne_zero 2 hz)
  convert h using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- b = ia, Q is the total charge squared. -/
theorem match_source {M Q : ℂ} (hm : M ≠ 0) (hz : x + M + b * y ≠ 0)
    (hq : Q = M ^ 2 - d ^ 2 + b ^ 2) :
    -op d (pole M b) x y / M + Q * (2 / (M * (x + M + b * y) ^ 3)) =
      2 * (x + M - b * y) / (x + M + b * y) ^ 3 := by
  rw [equation d hz, hq]
  field_simp
  ring

theorem real_source (r a y : ℝ) (hr : 0 < r) :
    (2 * ((r : ℂ) - Complex.I * a * y) / ((r : ℂ) + Complex.I * a * y) ^ 3).re =
      2 * RotationScalar.polynomial a r y / RotationScalar.sigma a r y ^ 3 := by
  let z := (r : ℂ) + Complex.I * a * y
  let w := (r : ℂ) - Complex.I * a * y
  have h : z * w = (RotationScalar.sigma a r y : ℂ) := by
    unfold z w RotationScalar.sigma
    push_cast
    linear_combination -(a : ℂ) ^ 2 * (y : ℂ) ^ 2 * Complex.I_sq
  have hn : z * w ≠ 0 := by
    rw [h]
    exact_mod_cast (RotationScalar.sigma_pos a y hr).ne'
  have hw := right_ne_zero_of_mul hn
  have he : 2 * w / z ^ 3 = 2 * w ^ 4 / (RotationScalar.sigma a r y : ℂ) ^ 3 := by
    rw [← h, mul_pow]
    field_simp
  change (2 * w / z ^ 3).re = _
  rw [he, ← Complex.ofReal_pow, Complex.div_ofReal_re]
  unfold w RotationScalar.polynomial
  simp [pow_succ, Complex.mul_re, Complex.mul_im]
  ring

end RotationPole
