module
public import LeanSmallProblems.CHSH.SharedInterval

/-! # Scalar estimates for a two-copy moment bound and finite report compatibility -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.Bins

def rad (a b c : ℝ) := Real.sqrt (a ^ 2 + b ^ 2 + 2 * a * b * c)

theorem rad_sq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    rad a b c ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b * c := Real.sq_sqrt (by positivity)

theorem slope {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : c ≤ d) :
    rad a b d ≤ rad a b c + (a + b) * (d - c) := by
  have h : 0 ≤ rad a b c := Real.sqrt_nonneg _
  have k := rad_sq ha hb hc
  have h1 : a ≤ rad a b c := by
    nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * a) hb) hc]
  have h2 : a * b ≤ rad a b c * (a + b) := by
    nlinarith [mul_le_mul_of_nonneg_right h1 hb]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg h (mul_nonneg (by positivity) (sub_nonneg.mpr hd)), ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hd), sq_nonneg ((a + b) * (d - c))]

/-- The two approximate measurement squares, evaluated on a spectral point. -/
theorem squares {t z p : ℝ} (ht : 0 < t) (hz : z ^ 2 = t ^ 2 + 2 * p) :
    ((1 + z / t) ^ 2 + (1 - z / t) ^ 2) / 4 = 1 + p / t ^ 2 ∧
    z * ((1 + z / t) ^ 2 - (1 - z / t) ^ 2) / 8 = t / 2 + p / t := by
  constructor <;> field_simp <;> nlinarith

variable {I : Type*} [Fintype I]

theorem spread (m v : I → ℝ) {e : ℝ} (mass : ∑ i, m i ≤ 1)
    (pos : ∀ i, 0 ≤ m i) (var : ∑ i, v i ≤ e ^ 2) (vp : ∀ i, 0 ≤ v i) (he : 0 ≤ e) :
    ∑ i, Real.sqrt (m i * v i) ≤ e := by
  simp_rw [Real.sqrt_mul (pos _)]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (m i)) (fun i => Real.sqrt (v i))
  simp_rw [Real.sq_sqrt (pos _), Real.sq_sqrt (vp _)] at h
  have le := mul_le_mul mass var (sum_nonneg fun i _ => vp i) zero_le_one
  nlinarith

/-- Budget-independent final loss estimate, for normalized prices. -/
theorem error {target value coarse x y e : ℝ}
    (angle : target ≤ coarse + x / 2)
    (test : coarse ≤ value + x * 3 / 4 + y / 2)
    (rho : x ≤ e) (psi : y ≤ e) (he : 0 ≤ e) :
    target ≤ value + 2 * e := by linarith

theorem depth {ε : ℝ} (he : 0 < ε) (m : ℕ) (hm : 4 / ε ^ 2 ≤ (m : ℝ)) :
    2 * Real.sqrt (1 / (m : ℝ)) ≤ ε := by
  have hm' : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) hm
  have k := (div_le_iff₀ (by positivity : 0 < ε ^ 2)).mp hm
  have h : 1 / (m : ℝ) ≤ (ε / 2) ^ 2 := (div_le_iff₀ hm').mpr (by nlinarith)
  linarith [(Real.sqrt_le_iff.mpr ⟨by positivity, h⟩ : Real.sqrt (1 / (m : ℝ)) ≤ ε / 2)]

section Algebra
variable {A : Type*} [Ring A]

theorem marginal (P : A) (Q : I → A) (p : P * P = P)
    (q : ∀ i, Q i * Q i = Q i) (unit : ∑ i, Q i = 1) :
    ∑ i, (P + Q i) ^ 2 = (Fintype.card I + 2) • P + 1 := by
  simp_rw [sq, add_mul, mul_add, p, q, sum_add_distrib]
  rw [sum_const, card_univ, ← mul_sum, ← sum_mul, unit, mul_one, one_mul, add_smul, two_smul]
  abel

theorem gain {d : ℝ} (hd : 0 < d) :
    1 / 2 < (d + 2) / (2 * d + 2) := by
  rw [lt_div_iff₀ (by positivity)]
  linarith
end Algebra
end CHSH.Quantum.Shared.Bins
