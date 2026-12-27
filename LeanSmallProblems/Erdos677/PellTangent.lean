module

public import LeanSmallProblems.Erdos677.DualPell

/-!
# K 为零时的两条反射同余

同时投影到 X = Y 与 X = -Y。用小整数 V 清掉因子 Y，
免去对两个中心的公因数另作假设。
-/

@[expose] public section
namespace Erdos677.PellTangent

variable {u v Q l X Y C n J V e : ℤ}

/-- 在 K = 0 时，从原叉积恢复两条线性关系和 J。 -/
theorem recover (hY : Y ≠ 0)
    (hk : u * Y ^ 2 - 2 * v * X * Y + Q * X ^ 2 = 0)
    (hs : v * Y - Q * X = l * Y)
    (hj : J = C * (u - Q) - 3 * (u * Y ^ 2 - Q * X ^ 2)) :
    u * Y - v * X = l * X ∧ J = C * (u - Q) - 6 * l * X * Y := by
  constructor
  · apply mul_left_cancel₀ hY
    linear_combination hk + X * hs
  · linear_combination hj - 3 * hk - 6 * X * hs

def residue (C n l J V e : ℤ) := 6 * l * V + (5 * J + 2 * e * n * l) * (J - 2 * e * C * l)

/-- 在两个反射方向上，消去中心变量，所得整除的右侧只依赖小参数。 -/
theorem tangent_dvd (he : e ^ 2 = 1)
    (hs : v * Y - Q * X = l * Y) (hr : u * Y - v * X = l * X)
    (hj : J = C * (u - Q) - 6 * l * X * Y)
    (hv : V = 5 * J * X * Y + n * l * (X ^ 2 + Y ^ 2)) :
    X - e * Y ∣ V * residue C n l J V e := by
  let w := 5 * J + 2 * e * n * l
  let b := 5 * J * Y + n * l * (X + e * Y)
  let a := C * (v + l + e * Q) - 6 * l * Y ^ 2
  have h1 : Y * (J - 2 * e * C * l + 6 * e * l * Y ^ 2) = (X - e * Y) * a := by
    unfold a
    linear_combination Y * hj + C * hr + e * C * hs + C * Q * Y * he
  have h2 : V = e * w * Y ^ 2 + (X - e * Y) * b := by
    unfold w b
    linear_combination hv - n * l * Y ^ 2 * he
  have h3 : Y * residue C n l J V e = (X - e * Y) * (w * a + 6 * l * Y * b) := by
    change Y * (6 * l * V + w * (J - 2 * e * C * l)) = _
    linear_combination w * h1 + 6 * l * Y * h2
  refine ⟨e * w * Y * (w * a + 6 * l * Y * b) + b * residue C n l J V e, ?_⟩
  linear_combination e * w * Y * h3 + residue C n l J V e * h2

/-- 两个小余数都在各自模数以内时，V 必为零。 -/
theorem tangent_zero (hs : v * Y - Q * X = l * Y) (hr : u * Y - v * X = l * X)
    (hj : J = C * (u - Q) - 6 * l * X * Y)
    (hv : V = 5 * J * X * Y + n * l * (X ^ 2 + Y ^ 2))
    (hl : l ≠ 0) (hJ : J ≠ 0) (hn : n ≠ 5 * C)
    (hp : |V * residue C n l J V 1| < |X - Y|)
    (hm : |V * residue C n l J V (-1)| < |X + Y|) : V = 0 := by
  have small (x y : ℤ) (hd : x ∣ y) (h : |y| < |x|) : y = 0 := by
    obtain ⟨z, rfl⟩ := hd
    by_cases hz : z = 0
    · simp [hz]
    rw [abs_mul] at h
    have hz1 : 1 ≤ |z| := abs_pos.mpr hz
    exact False.elim (not_lt_of_ge (le_mul_of_one_le_right (abs_nonneg x) hz1) h)
  have dp := tangent_dvd (by decide : (1 : ℤ) ^ 2 = 1) hs hr hj hv
  have dm := tangent_dvd (by decide : (-1 : ℤ) ^ 2 = 1) hs hr hj hv
  rw [one_mul] at dp
  rw [neg_one_mul, sub_neg_eq_add] at dm
  have h1 := small _ _ dp hp
  have h2 := small _ _ dm hm
  unfold residue at h1 h2
  apply mul_left_cancel₀ (show 4 * (n - 5 * C) * l * J ≠ 0 from
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (sub_ne_zero.mpr hn)) hl) hJ)
  linear_combination h1 - h2

end Erdos677.PellTangent
