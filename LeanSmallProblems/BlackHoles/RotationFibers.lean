module
public import LeanSmallProblems.BlackHoles.RotationDecision
public import Mathlib.Tactic.FieldSimp

/-! # Algebra in the simultaneous fiber argument -/
@[expose] public section
namespace RotationFibers

theorem radial {nX nV nM : ℝ} (h : nX = 2 * nV - nM) (hk : nX = 0) :
    2 * nV - nM = 0 := h.symm.trans hk

theorem homogenize {ι : Type*} (s : Finset ι) (x n : ι → ℝ) (t : ℝ)
    (h₀ : ∑ i ∈ s, n i = 0) (h₁ : ∑ i ∈ s, x i * n i = 0)
    (h₂ : ∑ i ∈ s, (x i) ^ 2 * n i = 0) :
    ∑ i ∈ s, (t + x i) ^ 2 * n i = 0 := by
  calc
    _ = ∑ i ∈ s, (t ^ 2 * n i + 2 * t * (x i * n i) + (x i) ^ 2 * n i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ = 0 := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, h₀, h₁, h₂]; ring

/-- The mixed difference on four distinct indices kills the additive summands. -/
theorem opposite {a b c d p q r s i j k l : ℝ} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a * r + c * p + i + k = 0) (had : a * s + d * p + i + l = 0)
    (hbc : b * r + c * q + j + k = 0) (hbd : b * s + d * q + j + l = 0) :
    (p - q) / (a - b) = -((r - s) / (c - d)) := by
  rw [← neg_div, div_eq_div_iff (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hcd)]
  linarith

theorem five_cycle {a b c d e : ℝ} (h₁ : a = -b) (h₂ : b = -c)
    (h₃ : c = -d) (h₄ : d = -e) (h₅ : e = -a) : a = 0 := by
  linarith

theorem triple_sums {a b c d : ℝ} (h₁ : a + b + c = 0) (h₂ : a + b + d = 0)
    (h₃ : a + c + d = 0) (h₄ : b + c + d = 0) : a = 0 := by linarith

theorem mixed_term {u v a b : ℝ} (h : 2 * v + 2 * u * (a + b) = 0) :
    v = -(a + b) * u ∧ 2 * u * v + a * u ^ 2 = -(a + 2 * b) * u ^ 2 := by
  have hv : v = -(a + b) * u := by linarith
  exact ⟨hv, by rw [hv]; ring⟩

theorem quartic (a p q x y : ℝ) :
    -(p * x * y + q * y ^ 2) ^ 2 * a / 2 =
      -(a * q ^ 2 / 2) * y ^ 4 - a * p * q * x * y ^ 3 - (a * p ^ 2 / 2) * x ^ 2 * y ^ 2 := by ring

theorem e_seven {c y : ℝ} (h : c * y ^ 3 = -1) :
    0 * 0 - (3 * c * y ^ 2) ^ 2 < 0 := by
  have hc : c ≠ 0 := by intro e; rw [e] at h; norm_num at h
  have hy : y ≠ 0 := by intro e; rw [e] at h; norm_num at h
  rw [zero_mul, zero_sub, neg_lt_zero]
  exact sq_pos_of_ne_zero (by positivity)

theorem double_sign {y w : ℝ} (h : y * w = -1) :
    2 * y * w < 0 := by linarith

/-- A test vector detecting a missing target continues to do so after perturbation. -/
theorem contrast {s a b t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 0)
    (h : 1 / 9 ≤ a) (he : |b - a| ≤ 1 / 10) :
    1 / 90 ≤ b - s * t := by
  linarith [neg_le_of_abs_le he, mul_nonpos_of_nonneg_of_nonpos hs ht]

theorem heavy {x : ℝ} (h : |x| ≤ 4 / 5) : 1 / 9 ≤ 1 - x ^ 2 := by
  rw [abs_le] at h
  nlinarith [h.1, h.2]

theorem odd_block {ι : Type*} (s : Finset ι) (w x sign : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (hm : ∑ i ∈ s, w i * x i = 0)
    (hW : ∑ i ∈ s, w i ≤ 9) (hd : 1 ≤ |∑ i ∈ s, w i * sign i|)
    (ha : ∀ i ∈ s, |sign i - x i| ≤ 1 - x i ^ 2) :
    ∃ i ∈ s, 1 / 9 ≤ 1 - x i ^ 2 := by
  by_contra! he
  have hn : s.Nonempty := by
    by_contra! hh
    norm_num [hh] at hd
  have hi : |∑ i ∈ s, w i * sign i| < 1 := by
    calc
      _ = |∑ i ∈ s, w i * (sign i - x i)| := by
        simp only [mul_sub, Finset.sum_sub_distrib, hm, sub_zero]
      _ ≤ ∑ i ∈ s, |w i * (sign i - x i)| := Finset.abs_sum_le_sum_abs _ _
      _ < ∑ i ∈ s, w i * (1 / 9) := by
        apply Finset.sum_lt_sum_of_nonempty hn
        intro i hi
        rw [abs_mul, abs_of_pos (hw i hi)]
        exact mul_lt_mul_of_pos_left ((ha i hi).trans_lt (he i hi)) (hw i hi)
      _ ≤ 1 := by rw [← Finset.sum_mul]; linarith
  exact hd.not_gt hi

theorem perturbation {x y u v : ℝ} (hx : |x| ≤ 1) (hu : |u| ≤ 1)
    (hy : |y - x| ≤ 1 / 500) (hv : |v - u| ≤ 1 / 500) :
    |y ^ 2 * v - x ^ 2 * u| ≤ 1 / 120 := by
  have h : |y| ≤ 501 / 500 := by linarith [abs_sub_abs_le_abs_sub y x]
  have h' : |y + x| ≤ 1001 / 500 := by linarith [abs_add_le y x]
  rw [show y ^ 2 * v - x ^ 2 * u =
    y ^ 2 * (v - u) + (y - x) * (y + x) * u by ring]
  apply (abs_add_le _ _).trans
  simp only [abs_mul, abs_pow]
  have h₁ := mul_le_mul (pow_le_pow_left₀ (abs_nonneg y) h 2) hv
    (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul (mul_le_mul hy h' (abs_nonneg _) (by positivity)) hu
    (abs_nonneg _) (by positivity)
  linarith

end RotationFibers
