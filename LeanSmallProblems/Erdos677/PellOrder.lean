module

public import LeanSmallProblems.Erdos677.PellConic

/-!
# 两个中心平方之比的首个误差项

只用整数比较两个根号前的系数，适用于独立平方类。
-/

@[expose] public section
namespace Erdos677.PellOrder

variable {p q a b c C D n K J U V : ℤ}

/-- 关键差值与 L 无关。 -/
theorem defect (hp : p = (5 * C * J + 3 * n * K) ^ 2 + 4 * a ^ 2 * D)
    (hq : q = (5 * C * J - 3 * n * K) ^ 2 + 4 * a ^ 2 * D)
    (hv : V - U = (n + 5 * C) * K * J) :
    q + 6 * n * V - (p + 6 * n * U) = 6 * n * (n - 5 * C) * K * J := by
  linear_combination hq - hp + 6 * n * hv

/-- 消去根号后，非零的一阶系数不可能在不同平方类间抵消。 -/
theorem separate (hp : p ≠ 0) (hab : a ≠ b)
    (hd : ¬ ∃ s : ℚ, s ^ 2 = (p : ℚ) * q) :
    q * a ^ 2 ≠ p * b ^ 2 := by
  intro he
  have ha : a ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero] at he
    have hb : b ≠ 0 := by omega
    exact mul_ne_zero hp (pow_ne_zero _ hb) he.symm
  apply hd
  refine ⟨(p : ℚ) * b / a, ?_⟩
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have he' : (q : ℚ) * a ^ 2 = p * (b : ℚ) ^ 2 := by exact_mod_cast he
  field_simp
  linear_combination -he'

/-- 重根以外两次方向展开的差。 -/
theorem shift {x y σ ρ A B M : ℝ}
    (hx : A = 2 * (C : ℝ) * n * σ + x)
    (hy : B = 2 * (C : ℝ) * n * ρ + y)
    (hd : x - y = 6 * (n : ℝ) * K)
    (hm : M = (C : ℝ) / 3) :
    6 * (n : ℝ) * (M * (ρ - σ) - K) = B - A := by
  rw [hm]
  linear_combination hx - hy + hd

/-- 正号曲线与真实配对乘积的四阶系数差。 -/
theorem fourth (k : ℝ) :
    2 * (k ^ 2 - 1) * (k ^ 2 - 4) / 45 - ((k ^ 2 - 1) / 3) ^ 2 / 4 =
    (k ^ 2 - 1) * (k ^ 2 - 9) / 60 := by
  ring

/-- 负号曲线不可能抵消真实中心的二阶项。 -/
theorem negative_gap {l C n B : ℝ} (hl : l ≠ 0) (hc : 0 < C) (hn : 5 * C < n)
    (he : 45 * B ^ 2 * (l ^ 2 + 1) ^ 2 =
      4 * C * l ^ 2 * (n * (l ^ 2 + 1) + 5 * C)) :
    (2 * C * l / 3) ^ 2 < B ^ 2 * (l ^ 2 + 1) := by
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 45 * (l ^ 2 + 1) by positivity)
  have ht : 0 < 4 * C * l ^ 2 * ((n - 5 * C) * (l ^ 2 + 1) + 5 * C) := by
    have := sub_pos.mpr hn
    positivity
  linarith only [he, ht]

/-- 一阶点的移位二次型常数为正时，异号共轭的范数关系不成立。 -/
theorem norm_gap {N H W m T : ℝ} (hn : 0 < N) (hh : N < H)
    (hm : 0 < m) (ht : 2 < T) :
    N * (4 * W ^ 2 - m ^ 2 * (T ^ 2 - 4)) ≠ 4 * H * W ^ 2 := by
  have hp : 0 < T ^ 2 - 4 := by nlinarith
  have h1 : 0 < N * m ^ 2 * (T ^ 2 - 4) := by positivity
  have h2 := mul_le_mul_of_nonneg_right hh.le (sq_nonneg W)
  linarith

end Erdos677.PellOrder
