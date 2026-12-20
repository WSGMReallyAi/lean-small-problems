module
public import LeanSmallProblems.BlackHoles.RotationAxisPair
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # A simultaneous calibration for a balanced family of signed rows -/
@[expose] public section
noncomputable section
namespace RotationAxisCalibrate

def height (x y : ℝ) := Real.log ((x + 1) ^ 2 + y ^ 2) - Real.log y

theorem velocity {x y : ℝ → ℝ} {t m n : ℝ} (hy : 0 < y t)
    (dx : HasDerivAt x (y t * n) t) (dy : HasDerivAt y (y t * m) t) :
    HasDerivAt (fun s => height (x s) (y s))
      (((y t ^ 2 - (x t + 1) ^ 2) * m + 2 * (x t + 1) * y t * n) /
        ((x t + 1) ^ 2 + y t ^ 2)) t := by
  have hd : (x t + 1) ^ 2 + y t ^ 2 ≠ 0 := by positivity
  have h := ((((dx.add_const 1).pow 2).add (dy.pow 2)).log hd).sub (dy.log hy.ne')
  convert h using 1
  · rfl
  simp only [Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

theorem unit {x y : ℝ} (hy : 0 < y) :
    ((y ^ 2 - (x + 1) ^ 2) / ((x + 1) ^ 2 + y ^ 2)) ^ 2 +
      (2 * (x + 1) * y / ((x + 1) ^ 2 + y ^ 2)) ^ 2 = 1 := by
  have hd : (x + 1) ^ 2 + y ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem circle {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) (hy : 0 < y) :
    (y ^ 2 - (x + 1) ^ 2) / ((x + 1) ^ 2 + y ^ 2) = -x ∧
    2 * (x + 1) * y / ((x + 1) ^ 2 + y ^ 2) = y := by
  have hd : (x + 1) ^ 2 + y ^ 2 ≠ 0 := by positivity
  constructor <;> rw [div_eq_iff hd]
  · linear_combination (x + 1) * h
  · linear_combination -y * h

theorem row {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) (u m n : ℝ) :
    2 * u * (a * m + b * n) ≤ u ^ 2 + m ^ 2 + n ^ 2 := by
  linarith only [sq_nonneg (m - u * a), sq_nonneg (n - u * b),
    congrArg (fun z : ℝ => u ^ 2 * z) h]

variable {ι : Type*} [Fintype ι]

theorem calibration (r a b m n : ι → ℝ) (u d v e : ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = 1)
    (hc : ∀ i, a i ^ 2 + b i ^ 2 = 1)
    (hb : ∑ i, r i * m i ^ 2 ≤ v - 2 * d + (1 - u ^ 2))
    (he : v + ∑ i, r i * n i ^ 2 ≤ e) :
    2 * (d + u * ∑ i, r i * (a i * m i + b i * n i)) ≤ e + 1 := by
  have h : ∑ i, 2 * u * (r i * (a i * m i + b i * n i)) ≤
      ∑ i, (r i * u ^ 2 + r i * m i ^ 2 + r i * n i ^ 2) := by
    apply Finset.sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_left (row (hc i) u (m i) (n i)) (hr i)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hs] at h
  linarith

theorem variance (r x : ι → ℝ) (m : ℝ)
    (h : ∑ i, r i = 1) (hx : ∑ i, r i * x i = m) :
    ∑ i, r i * (x i - m) ^ 2 = ∑ i, r i * x i ^ 2 - m ^ 2 := by
  calc
    _ = ∑ i, (r i * x i ^ 2 - 2 * m * (r i * x i) + r i * m ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, h, hx]
      ring

end RotationAxisCalibrate
