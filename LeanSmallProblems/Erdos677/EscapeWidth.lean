module

public import Mathlib

/-!
# 带无穷远分歧的次数预算

假设目标节点数上界和黎曼–赫尔维茨给出的次数不等式。
这里只证明由这些输入导出用于 Laurent 展开的严格宽度范围。
-/

@[expose] public section
namespace Erdos677.EscapeWidth

variable {l N r h : ℤ}

def budget (l N : ℤ) := l * (l - 2) - 2 * N

theorem odd_case (hl : 7 ≤ l) (hn : N ≤ l - 3) :
    3 * l ≤ budget l N ∧ l ^ 2 ≤ 2 * budget l N := by
  unfold budget
  constructor <;> nlinarith [sq_nonneg (l - 7)]

theorem even_case (hl : 8 ≤ l) (hn : N ≤ 2 * l - 6) :
    3 * l ≤ budget l N ∧ l ^ 2 ≤ 3 * budget l N := by
  unfold budget
  constructor <;> nlinarith [sq_nonneg (l - 8)]

theorem smooth (hl : 5 ≤ l) :
    3 * l ≤ budget l 0 ∧ l ^ 2 ≤ 2 * budget l 0 := by
  unfold budget
  constructor <;> nlinarith [sq_nonneg (l - 5)]

theorem width (hl : 5 ≤ l) (hr : 0 < r) (hh : 0 < h)
    (h₁ : 3 * l ≤ budget l N) (h₂ : h * budget l N ≤ l * (r * l - 2)) :
    3 * h < r * l ∧ h + r < r * l := by
  have hw : 3 * h < r * l := by
    apply lt_of_mul_lt_mul_left _ (by omega : 0 ≤ l)
    nlinarith [mul_le_mul_of_nonneg_left h₁ hh.le]
  exact ⟨hw,by nlinarith⟩

theorem scale {c : ℤ} (hl : 5 ≤ l) (hh : 0 < h) (hc : 0 < c)
    (h₁ : l ^ 2 ≤ c * budget l N) (h₂ : h * budget l N ≤ l * (r * l - 2)) :
    h < c * r := by
  apply lt_of_mul_lt_mul_left _ (sq_nonneg l)
  nlinarith [mul_le_mul_of_nonneg_left h₁ hh.le,mul_le_mul_of_nonneg_left h₂ hc.le,
    mul_pos hc (show 0 < l by omega)]

end Erdos677.EscapeWidth
