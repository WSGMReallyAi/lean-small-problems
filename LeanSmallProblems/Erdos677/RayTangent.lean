module

public import LeanSmallProblems.Erdos677.RayRound

/-!
# 用有理切线的严格单侧误差读取平方

把解析估计集中在函数值、斜率、切线余项三个输入。
代数部分只用有理数，可以同时检测约分后分母和任意多个放大平方。
-/

@[expose] public section
namespace Erdos677.Ray

def tangentValue (R y d : ℚ) := R + (y - R) / (1 - d)

/-- 给定非负截断误差和严格正的切线余项，得到单侧误差。 -/
theorem tangent_window {R s y d f a z : ℚ}
    (ha : 7 * a ≤ 8 * s) (hd : 7 * d ≤ 1)
    (hf : s ≤ f) (hf' : 24 * (f - s) ≤ a * z ^ 4)
    (ht : 0 < y - (R - s) * d - f)
    (ht' : 6 * (y - (R - s) * d - f) < a * z ^ 4) :
    s < tangentValue R y d ∧ 18 * (tangentValue R y d - s) < 5 * s * z ^ 4 := by
  have hd' : 0 < 1 - d := by linarith
  have he : (1 - d) * (tangentValue R y d - s) = y - (R - s) * d - f + (f - s) := by
    unfold tangentValue
    field_simp
    ring
  have hl : 0 < tangentValue R y d - s :=
    pos_of_mul_pos_right (by rw [he]; linarith only [ht,hf]) hd'.le
  refine ⟨sub_pos.mp hl, ?_⟩
  linarith only [he, hf', ht', mul_le_mul_of_nonneg_right ha (show 0 ≤ z ^ 4 by positivity),
    mul_le_mul_of_nonneg_right hd hl.le]

/-- 任一严格右侧有理逼近都要求约分后分母超过相应精度。 -/
theorem strict_denominator {U : ℚ} {s M : ℕ} (hs : (s : ℚ) < U)
    (hu : (M : ℚ) * (U - s) < 1) : M < U.den := by
  have hd : 0 < (U.den : ℚ) := by exact_mod_cast U.den_pos
  have he : (U.num : ℚ) = U * U.den := (div_eq_iff hd.ne').mp U.num_div_den
  have hn : (s : ℤ) * U.den < U.num := by
    have ht : (s : ℚ) * U.den < U.num := he.symm ▸ mul_lt_mul_of_pos_right hs hd
    exact_mod_cast ht
  have ht : (s : ℚ) * U.den + 1 ≤ U.num := by exact_mod_cast Int.add_one_le_of_lt hn
  by_contra! h
  have hq : (U.den : ℚ) ≤ M := by exact_mod_cast h
  linarith only [ht, he, hu, mul_le_mul_of_nonneg_right hq (sub_pos.mpr hs).le]

/-- 同时读取所有满足 r² ≤ M 的整数倍平方。 -/
theorem strict_square_read {U : ℚ} {g M r : ℕ} (hs : (g : ℚ) ^ 2 < U)
    (hu : (M : ℚ) * (U - (g : ℚ) ^ 2) < 1) (hr : r ^ 2 ≤ M) :
    ⌊(r : ℚ) ^ 2 * U⌋₊ = (r * g) ^ 2 := by
  have h0 : 0 ≤ U := (sq_nonneg _).trans hs.le
  rw [Nat.floor_eq_iff (by positivity)]
  push_cast
  have hr' : (r : ℚ) ^ 2 ≤ M := by exact_mod_cast hr
  constructor
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hs.le (sq_nonneg _)
  · linarith only [hu,mul_le_mul_of_nonneg_right hr' (sub_pos.mpr hs).le]

/-- 精度只需一次对照长度和高度。 -/
theorem tangent_precision {U z : ℚ} {g q : ℕ}
    (he : 18 * (U - (g : ℚ) ^ 2) < 5 * (g : ℚ) ^ 2 * z ^ 4)
    (hz : 81 * (q : ℚ) ^ 2 * (g : ℚ) ^ 2 * z ^ 4 < 4) :
    ((72 * q ^ 2 : ℕ) : ℚ) * (U - (g : ℚ) ^ 2) < 1 := by
  push_cast
  linarith only [mul_le_mul_of_nonneg_left he.le (sq_nonneg (q : ℚ)), hz]

/-- 范围内任意整数倍共享一次读数。 -/
theorem strict_multiple_read {U : ℚ} {s M v : ℕ} (hs : (s : ℚ) < U)
    (hu : (M : ℚ) * (U - s) < 1) (hv : v ≤ M) :
    ⌊(v : ℚ) * U⌋₊ = v * s := by
  have h0 : 0 ≤ U := (Nat.cast_nonneg s).trans hs.le
  rw [Nat.floor_eq_iff (by positivity), Nat.cast_mul]
  have hv' : (v : ℚ) ≤ M := by exact_mod_cast hv
  exact ⟨mul_le_mul_of_nonneg_left hs.le (by positivity),
    by linarith only [hu, mul_le_mul_of_nonneg_right hv' (sub_pos.mpr hs).le]⟩

/-- 把任意仿射整除改写为开区间内有一个指定模数的倍数。常数项允许负值。 -/
theorem strict_residue {U : ℚ} {s M : ℕ} (hs : (s : ℚ) < U)
    (hu : (M : ℚ) * (U - s) < 1)
    {a : ℤ} (ha : 0 < a) (ham : a ≤ (M : ℤ)) (b N : ℤ) :
    N ∣ a * (s : ℤ) + b ↔
    ∃ t : ℤ, 0 < (a : ℚ) * U + b - (N : ℚ) * t ∧
      (M : ℚ) * ((a : ℚ) * U + b - (N : ℚ) * t) < a := by
  have ha' : 0 < (a : ℚ) := by exact_mod_cast ha
  have ham' : (a : ℚ) ≤ M := by exact_mod_cast ham
  have hm : 0 < (M : ℚ) := ha'.trans_le ham'
  have hl := mul_pos ha' (sub_pos.mpr hs)
  have hh := mul_lt_mul_of_pos_left hu ha'
  constructor
  · rintro ⟨t, ht⟩
    have he : (a : ℚ) * s + b = (N : ℚ) * t := by exact_mod_cast ht
    refine ⟨t, ?_, ?_⟩ <;> rw [← he] <;> linarith only [hl, hh]
  · rintro ⟨t, ht, ht'⟩
    refine ⟨t, ?_⟩
    rcases lt_trichotomy (a * (s : ℤ) + b) (N * t) with h | h | h
    · have he : (a : ℚ) * s + b + 1 ≤ (N : ℚ) * t := by
        exact_mod_cast Int.add_one_le_of_lt h
      linarith only [hh, mul_pos hm ht, mul_le_mul_of_nonneg_left he hm.le, ham']
    · exact h
    · have he : (N : ℚ) * t + 1 ≤ (a : ℚ) * s + b := by
        exact_mod_cast Int.add_one_le_of_lt h
      linarith only [ht', mul_pos hm hl, mul_le_mul_of_nonneg_left he hm.le, ham']

end Erdos677.Ray
