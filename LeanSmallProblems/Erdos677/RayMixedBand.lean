module

public import LeanSmallProblems.Erdos677.RayTrace

/-!
# 高度带内的二次型读数

用一个带符号的中心误差统一所有整数系数。不存在候选的充分条件是
任一合法线性组合在所给精度内没有整数读数。
-/

@[expose] public section
namespace Erdos677.Ray

def mixedForm {α : Type*} [CommRing α] (a b c x y : α) :=
  a * x ^ 2 + b * x * y + c * y ^ 2

/-- 整个误差只用两个实数输入，和系数选择无关。 -/
theorem mixed_expansion (a b c x y ξ M : ℝ) :
    mixedForm a b c x y + (2 * a * ξ + b) * M =
    y ^ 2 * (a * ξ ^ 2 + b * ξ + c) +
      (2 * a * ξ + b) * (x * y - ξ * y ^ 2 + M) + a * (x - ξ * y) ^ 2 := by
  unfold mixedForm
  ring

theorem mixed_bound {a b c x y ξ M T H L E J : ℝ}
    (hξ : |ξ| ≤ 4) (hy : y ^ 2 ≤ 4 * T ^ 2)
    (ha : |a| ≤ H) (hb : |b| ≤ H) (hl : |a * ξ ^ 2 + b * ξ + c| ≤ L)
    (he : |x * y - ξ * y ^ 2 + M| ≤ E) (hj : (x - ξ * y) ^ 2 ≤ J) :
    |mixedForm a b c x y + (2 * a * ξ + b) * M| ≤
      4 * T ^ 2 * L + 9 * H * E + H * J := by
  have hh := (abs_nonneg _).trans ha
  have hq : |2 * a * ξ + b| ≤ 9 * H := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hp := mul_le_mul (mul_le_mul_of_nonneg_left ha (show (0 : ℝ) ≤ 2 by norm_num))
      hξ (abs_nonneg _) (by positivity)
    linarith only [hb,hp]
  rw [mixed_expansion]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul,abs_of_nonneg (sq_nonneg y)]
    exact mul_le_mul hy hl (abs_nonneg _) (by positivity)
  · rw [abs_mul]
    exact mul_le_mul hq he (abs_nonneg _) (by positivity)
  · rw [abs_mul,abs_of_nonneg (sq_nonneg (x - ξ * y))]
    exact mul_le_mul ha hj (sq_nonneg _) hh

/-- 每条可用行在整个高度带内的整数读数唯一。 -/
theorem mixed_integer_read {a b c x y : ℤ} {ξ M T H L E J : ℝ}
    (hξ : |ξ| ≤ 4) (hy : (y : ℝ) ^ 2 ≤ 4 * T ^ 2)
    (ha : |(a : ℝ)| ≤ H) (hb : |(b : ℝ)| ≤ H)
    (hl : |a * ξ ^ 2 + b * ξ + c| ≤ L)
    (he : |(x : ℝ) * y - ξ * y ^ 2 + M| ≤ E) (hj : ((x : ℝ) - ξ * y) ^ 2 ≤ J)
    (hsmall : 4 * T ^ 2 * L + 9 * H * E + H * J < 1 / 2) :
    ⌊-(2 * a * ξ + b) * M + 1 / 2⌋ = mixedForm a b c x y := by
  have h := abs_lt.mp ((mixed_bound hξ hy ha hb hl he hj).trans_lt hsmall)
  rw [Int.floor_eq_iff]
  unfold mixedForm at *
  push_cast
  constructor <;> linarith only [h.1,h.2]

/-- 两点在所有可读行上相合时，任意两行的叉积给出可能的差方向。 -/
theorem mixed_cross {a b c d e f x y z : ℤ}
    (h : a * x + b * y + c * z = 0) (g : d * x + e * y + f * z = 0) :
    (a * e - b * d) * x = (b * f - c * e) * z ∧
    (a * e - b * d) * y = (c * d - a * f) * z := by
  constructor
  · linear_combination e * h - b * g
  · linear_combination a * g - d * h

theorem mixed_square_identity {α : Type*} [CommRing α] (a b c x y : α) :
    (2 * a * x + b * y) ^ 2 =
      4 * a * mixedForm a b c x y + (b ^ 2 - 4 * a * c) * y ^ 2 := by
  unfold mixedForm
  ring

/-- 三条独立可读行唯一确定整组平方坐标。 -/
theorem mixed_det_unique {a b c d e f g h i x y z : ℤ}
    (h₁ : a * x + b * y + c * z = 0) (h₂ : d * x + e * y + f * z = 0)
    (h₃ : g * x + h * y + i * z = 0)
    (hn : a * (e * i - f * h) + b * (f * g - d * i) + c * (d * h - e * g) ≠ 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  refine ⟨(mul_eq_zero.mp (show _ * x = 0 from ?_)).resolve_left hn,
    (mul_eq_zero.mp (show _ * y = 0 from ?_)).resolve_left hn,
    (mul_eq_zero.mp (show _ * z = 0 from ?_)).resolve_left hn⟩
  · linear_combination (e * i - f * h) * h₁ + (c * h - b * i) * h₂ + (b * f - c * e) * h₃
  · linear_combination (f * g - d * i) * h₁ + (a * i - c * g) * h₂ + (c * d - a * f) * h₃
  · linear_combination (d * h - e * g) * h₁ + (b * g - a * h) * h₂ + (a * e - b * d) * h₃

end Erdos677.Ray
