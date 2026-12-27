module

public import LeanSmallProblems.Erdos677.RayScaledCut

/-!
# 由前三个系数同时读取两个中心

把前三个系数依次写成 A、B、C，首两次综合除法的非负余数为 u、v。
这里不要求系数来自乘积，只使用余数界及显式高度条件。
-/

@[expose] public section
namespace Erdos677.Ray

/-- 以相邻系数的比值之差估计正根。误差双侧有界。 -/
theorem corrected_error {s A B C u v : ℤ}
    (hs : 0 < s) (hB : 0 < B) (hC : 0 < C)
    (hv : 0 ≤ v) (h₁ : B = s * A + u) (h₂ : C = s * u + v)
    (h₃ : 3 * s * v * B ≤ 2 * C ^ 2) (h₄ : 6 * C ≤ s * B) :
    2 * C ^ 2 ≤ 9 * s ^ 2 * ((B ^ 2 - A * C) - s * (A * B)) ∧
    s ^ 2 * ((B ^ 2 - A * C) - s * (A * B)) ≤ C ^ 2 := by
  have hv' : 9 * v ≤ C := by
    apply le_of_mul_le_mul_left _ hC
    linarith only [h₃, mul_le_mul_of_nonneg_right h₄ hv]
  have hid : s ^ 2 * ((B ^ 2 - A * C) - s * (A * B)) = s * u * C - s * v * B := by
    rw [h₁, h₂]
    ring
  constructor
  · have hl : 8 * C ≤ 9 * s * u := by linarith only [h₂, hv']
    linarith only [hid, h₃, mul_le_mul_of_nonneg_right hl hC.le]
  · have hz : 0 ≤ s * v * B := by positivity
    have hl : s * u ≤ C := by linarith only [h₂, hv]
    linarith only [hid, hz, mul_le_mul_of_nonneg_right hl hC.le]

/-- 只要相对高度足够，修正值在真平方右侧，且误差小于尺度的 2/(9q)。 -/
theorem corrected_window {g q A B C u v : ℤ}
    (hg : 0 < g) (hq : 0 < q) (hB : 0 < B) (hC : 0 < C)
    (hv : 0 ≤ v) (h₁ : B = g ^ 2 * A + u) (h₂ : C = g ^ 2 * u + v)
    (h₃ : 3 * g ^ 2 * v * B ≤ 2 * C ^ 2) (h₄ : 6 * C ≤ g ^ 2 * B)
    (h₅ : 9 * q * C ^ 2 < 2 * g * (g ^ 2 * B - C) * B) :
    0 < (B ^ 2 - A * C) - g ^ 2 * (A * B) ∧
    9 * q * ((B ^ 2 - A * C) - g ^ 2 * (A * B)) < 2 * g * (A * B) := by
  obtain ⟨hl,hr⟩ := corrected_error (by positivity) hB hC hv h₁ h₂ h₃ h₄
  constructor
  · exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hl) (by positivity)
  · have he : g ^ 2 * B - C ≤ (g ^ 2) ^ 2 * A := by
      rw [h₁,h₂]
      linarith only [hv]
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (g ^ 2) ^ 2 by positivity)
    linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ 9 * q by positivity), h₅,
      mul_le_mul_of_nonneg_left he (show 0 ≤ 2 * g * B by positivity)]

/-- 无需选定 g 的素因数结构。低阶比值界和二次高度下界已经足够。 -/
theorem corrected_height {k q g B C : ℤ} (hk : 4 ≤ k)
    (hq : 0 < q) (hg : 0 < g) (hB : 0 < B) (hC : 0 < C)
    (hY : 2 * k ^ 2 + k ≤ 4 * q * g) (hr : 6 * q ^ 2 * C ≤ k ^ 3 * B) :
    6 * C ≤ g ^ 2 * B ∧ 9 * q * C ^ 2 < 2 * g * (g ^ 2 * B - C) * B := by
  have hk' : 0 < k := by omega
  have hy : (2 * k ^ 2 + k) ^ 2 ≤ (4 * q * g) ^ 2 := by gcongr
  have hc : k ^ 4 * B < 4 * q ^ 2 * (g ^ 2 * B - C) := by
    linarith only [mul_le_mul_of_nonneg_right hy hB.le, hr,
      show 0 < k ^ 3 * B by positivity, show 0 < k ^ 2 * B by positivity]
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < q ^ 2 by positivity)
    linarith only [hc, hr, mul_le_mul_of_nonneg_right hk (show 0 ≤ k ^ 3 * B by positivity),
      show 0 < q ^ 2 * C by positivity]
  · have hd : (6 * q ^ 2 * C) ^ 2 ≤ (k ^ 3 * B) ^ 2 := by gcongr
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4 * q ^ 3 by positivity)
    linarith only [hd, mul_lt_mul_of_pos_left hc (show 0 < 2 * q * g * B by positivity),
      mul_le_mul_of_nonneg_right hY (show 0 ≤ k ^ 4 * B ^ 2 by positivity),
      show 0 < k ^ 5 * B ^ 2 by positivity]

/-- 窗口对所有不超过 4q 的正整数倍同时适用。整除后取自然数平方根即可。 -/
theorem corrected_read {g q r : ℕ} {W V : ℤ}
    (hg : 0 < g) (hr : 0 < r) (hrq : r ≤ 4 * q) (hV : 0 < V)
    (hl : 0 < W - (g : ℤ) ^ 2 * V)
    (hu : 9 * (q : ℤ) * (W - (g : ℤ) ^ 2 * V) < 2 * (g : ℤ) * V) :
    Nat.sqrt ((((r : ℤ) ^ 2 * W).toNat) / V.toNat) = r * g := by
  have hg' : 0 < (g : ℤ) := by exact_mod_cast hg
  have hr' : 0 < (r : ℤ) := by exact_mod_cast hr
  have hq' : (r : ℤ) ≤ 4 * q := by exact_mod_cast hrq
  have hW : 0 < W := by linarith only [hl, show 0 < (g : ℤ) ^ 2 * V by positivity]
  have hV' : 0 < V.toNat := by omega
  have hs : (r : ℤ) * (W - (g : ℤ) ^ 2 * V) < (g : ℤ) * V := by
    linarith only [hu, mul_le_mul_of_nonneg_right hq' hl.le,
      show 0 < (g : ℤ) * V by positivity]
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.sqrt_lt, Nat.div_lt_iff_lt_mul hV']
    zify
    rw [Int.toNat_of_nonneg (by positivity),Int.toNat_of_nonneg hV.le]
    linarith only [mul_lt_mul_of_pos_left hs hr', hV,
      show 0 < (r : ℤ) * g * V by positivity]
  · rw [Nat.le_sqrt, Nat.le_div_iff_mul_le hV']
    zify
    rw [Int.toNat_of_nonneg hV.le,Int.toNat_of_nonneg (by positivity)]
    linarith only [mul_pos (show 0 < (r : ℤ) ^ 2 by positivity) hl]

/-- 三系数恢复公式。依次取 r=1、q、p 可恢复尺度和两个中心。 -/
theorem three_coefficients {g q r : ℕ} {k A B C u v : ℤ}
    (hk : 4 ≤ k) (hg : 0 < g) (hq : 0 < q) (hr : 0 < r) (hrq : r ≤ 4 * q)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hv : 0 ≤ v)
    (h₁ : B = (g : ℤ) ^ 2 * A + u) (h₂ : C = (g : ℤ) ^ 2 * u + v)
    (h₃ : 3 * (g : ℤ) ^ 2 * v * B ≤ 2 * C ^ 2)
    (hY : 2 * k ^ 2 + k ≤ 4 * (q : ℤ) * g) (hR : 6 * (q : ℤ) ^ 2 * C ≤ k ^ 3 * B) :
    Nat.sqrt (((r : ℤ) ^ 2 * (B ^ 2 - A * C)).toNat / (A * B).toNat) = r * g := by
  have hg' : 0 < (g : ℤ) := by exact_mod_cast hg
  have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
  obtain ⟨h₄, h₅⟩ := corrected_height hk hq' hg' hB hC hY hR
  obtain ⟨hl, hu⟩ := corrected_window hg' hq' hB hC hv h₁ h₂ h₃ h₄ h₅
  exact corrected_read hg hr hrq (by positivity) hl (by linarith only [hu])

end Erdos677.Ray
