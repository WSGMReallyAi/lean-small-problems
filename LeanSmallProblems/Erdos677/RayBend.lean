module

public import LeanSmallProblems.Erdos677.RayMixedBand

/-!
# 二阶误差下的整数行

在行上约束二阶系数 W，替代对 a 和 b 各自施加同样的上界。
-/

@[expose] public section
namespace Erdos677.Ray

def bendWeight {α : Type*} [CommRing α] (a b n m ξ : α) :=
  2 * a * n * ξ * (ξ ^ 2 + 1) + b * ((n + m) * ξ ^ 2 + (n - m))

/-- 主项与二阶修正共用相同的偏移矩。清分母后在 ξ 趋近 1 时仍有意义。 -/
theorem bend_weight_eq (a b C n w ξ M E : ℝ)
    (hw : ξ * w = ξ ^ 2 - 1) (hM : 6 * M = C * w)
    (hE : 360 * ξ ^ 2 * E = -C * w * ((n + 5 * C) * ξ ^ 2 + (n - 5 * C))) :
    360 * ξ ^ 2 * (a * M ^ 2 + (2 * a * ξ + b) * E) =
      -C * w * bendWeight a b n (5 * C) ξ := by
  unfold bendWeight
  linear_combination (2 * a * ξ + b) * hE +
    10 * a * ξ ^ 2 * (6 * M + C * w) * hM + 10 * a * C ^ 2 * ξ * w * hw

theorem bend_expansion (a b c x y ξ M E v : ℝ) :
    mixedForm a b c x y + (2 * a * ξ + b) * M =
      y ^ 2 * (a * ξ ^ 2 + b * ξ + c) +
      (a * M ^ 2 + (2 * a * ξ + b) * E) * v +
      ((2 * a * ξ + b) * (x * y - ξ * y ^ 2 + M - E * v) +
      a * ((x - ξ * y) ^ 2 - M ^ 2 * v)) := by
  unfold mixedForm
  ring

theorem bend_integer_read {a b c x y : ℤ} {ξ M E v : ℝ}
    (hp : |(y : ℝ) ^ 2 * (a * ξ ^ 2 + b * ξ + c)| ≤ 1 / 4)
    (hk : |(a * M ^ 2 + (2 * a * ξ + b) * E) * v| ≤ 1 / 9)
    (he : |(2 * a * ξ + b) * ((x : ℝ) * y - ξ * y ^ 2 + M - E * v) +
      a * (((x : ℝ) - ξ * y) ^ 2 - M ^ 2 * v)| ≤ 1 / 20) :
    ⌊-(2 * a * ξ + b) * M + 1 / 2⌋ = mixedForm a b c x y := by
  have h : |mixedForm (a : ℝ) b c x y + (2 * a * ξ + b) * M| < 1 / 2 := by
    rw [bend_expansion _ _ _ _ _ _ _ E v]
    exact lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hp hk)) he)) (by norm_num)
  rw [Int.floor_eq_iff]
  unfold mixedForm at *
  push_cast
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  constructor <;> linarith only [h₁,h₂]

/-- 把在同一个 ξ 处小的两个量消到一次。 -/
theorem bend_linear {α : Type*} [CommRing α] (a b c n m ξ : α) :
    a * bendWeight a b n m ξ - (2 * a * n * ξ - b * (n - m)) *
      (a * ξ ^ 2 + b * ξ + c) =
    ((n - m) * b ^ 2 + 2 * a * n * (a - c)) * ξ + (n - m) * b * (a + c) := by
  unfold bendWeight
  ring

/-- 消元的两个整数系数不同时为零。 -/
theorem bend_nonvanishing {a b c n d : ℝ} (hn : 0 < n) (hd : 0 < d)
    (h : a ≠ 0 ∨ b ≠ 0) (hc : b = 0 → c ≠ a) :
    (d * b ^ 2 + 2 * a * n * (a - c)) ≠ 0 ∨ d * b * (a + c) ≠ 0 := by
  by_cases hb : b = 0
  · have ha := h.resolve_right (not_not.mpr hb)
    rw [hb, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
    left
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) hn.ne')
      (sub_ne_zero.mpr (hc hb).symm)
  by_cases hs : a + c = 0
  · left
    have hpos : 0 < d * b ^ 2 := by positivity
    rw [show c = -a by linarith only [hs]]
    nlinarith only [hpos, mul_nonneg hn.le (sq_nonneg a)]
  · exact Or.inr (mul_ne_zero (mul_ne_zero hd.ne' hb) hs)

end Erdos677.Ray
