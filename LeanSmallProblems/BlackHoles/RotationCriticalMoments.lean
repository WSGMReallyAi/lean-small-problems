module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-! # Coupling moments and the scalar fold -/
@[expose] public section
namespace RotationCriticalMoments

variable {ι : Type*} [Fintype ι]

/-- The component of the vector of squares perpendicular to constants. -/
theorem centered (p x : ι → ℝ) (h : ∑ i, p i = 1) (m : ℝ)
    (hm : ∑ i, p i * x i ^ 2 = m) :
    ∑ i, p i * (x i ^ 2 - m) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm, h, one_mul, sub_self]

theorem perpendicular (p x y : ι → ℝ) (m : ℝ)
    (hy : ∑ i, p i * y i = 0) (h3 : ∑ i, p i * x i ^ 2 * y i = 0) :
    ∑ i, p i * (x i ^ 2 - m) * y i = 0 := by
  simp_rw [show ∀ i, p i * (x i ^ 2 - m) * y i =
      p i * x i ^ 2 * y i - p i * y i * m from fun i => by ring]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h3, hy, zero_mul, sub_zero]

theorem variance (p x : ι → ℝ) (h : ∑ i, p i = 1) (m : ℝ)
    (hm : ∑ i, p i * x i ^ 2 = m) :
    ∑ i, p i * (x i ^ 2 - m) ^ 2 = ∑ i, p i * x i ^ 4 - m ^ 2 := by
  simp_rw [show ∀ i, p i * (x i ^ 2 - m) ^ 2 =
      p i * x i ^ 4 - p i * x i ^ 2 * (2 * m) + p i * m ^ 2 from fun i => by ring]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, hm, h]
  ring

/-- K is the old quartic coefficient and R the raw electromagnetic term.
The orthogonal correction lowers the latter by B. -/
theorem quartic (p x : ι → ℝ) (h : ∑ i, p i = 1) (hp : ∀ i, 0 ≤ p i)
    {m K R B : ℝ} (hm : ∑ i, p i * x i ^ 2 = m)
    (hk : 0 < K) (he : B ≤ R) (hn : m ≠ 0) :
    0 < (K - R) * m ^ 2 + R * (∑ i, p i * x i ^ 4) -
      B * (∑ i, p i * (x i ^ 2 - m) ^ 2) := by
  have hv : 0 ≤ ∑ i, p i * (x i ^ 2 - m) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  rw [variance p x h m hm] at hv ⊢
  linarith only [mul_pos hk (sq_pos_of_ne_zero hn), mul_nonneg (sub_nonneg.mpr he) hv]

/-- The third moment of any centered, standardized two-point law
with support {a,-b} is a - b. -/
theorem binary {a b p : ℝ} (hc : p * a - (1 - p) * b = 0)
    (hv : p * a ^ 2 + (1 - p) * b ^ 2 = 1) :
    p * a ^ 3 - (1 - p) * b ^ 3 = a - b := by
  linear_combination a * b * hc + (a - b) * hv

theorem skew_example :
    let p : ℝ := 1 / 5
    let a : ℝ := 2
    let b : ℝ := 1 / 2
    p * a - (1 - p) * b = 0 ∧ p * a ^ 2 + (1 - p) * b ^ 2 = 1 ∧
      p * a ^ 3 - (1 - p) * b ^ 3 = 3 / 2 := by
  norm_num

/-- On the forbidden side a quadratic fold has no nearby preimage. -/
theorem fold {x d c r : ℝ} (hc : 0 < c) (hd : d < 0)
    (hr : |r| ≤ c / 2 * x ^ 2) : d ≠ c * x ^ 2 + r := by
  linarith [neg_le_abs r, mul_nonneg hc.le (sq_nonneg x)]

/-- Two nonzero, opposite-sign pairs can have any prescribed outer
strength above the critical value. The inner pair is subcritical. -/
theorem strong_mix {A B s : ℝ} (hb : 0 < B) (hs : B < s) (ha : s < A) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ p * A ^ 2 + (1 - p) * B ^ 2 = s ^ 2 := by
  have h₁ : 0 < s ^ 2 - B ^ 2 := by nlinarith
  have h₂ : s ^ 2 - B ^ 2 < A ^ 2 - B ^ 2 := by nlinarith
  have h₃ := h₁.trans h₂
  refine ⟨(s ^ 2 - B ^ 2) / (A ^ 2 - B ^ 2), div_pos h₁ h₃, (div_lt_one h₃).mpr h₂, ?_⟩
  field_simp
  ring

end RotationCriticalMoments
