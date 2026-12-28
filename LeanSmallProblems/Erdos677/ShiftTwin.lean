module

public import LeanSmallProblems.Erdos677.ShiftBarrier
public import LeanSmallProblems.Erdos677.ShiftRatio

/-!
# 同一乘积方程的正负整数根

参考区间无需同值，甚至无需知道它们的损耗。
只要原系数比不超过 4^k，就可对负反射位置给出统一排除。
-/

@[expose] public section
namespace Erdos677.ShiftTwin
open RatioGap Period

variable {a b k n d A B : ℕ}

theorem compare (hk : 0 < k) (hp : prodI b k ≤ 4 ^ k * prodI a k) :
    center b k ≤ 4 * center a k := by
  rcases le_total a b with h|h
  · have ha : 0 < prodI a k := by rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _
    apply (Nat.pow_le_pow_iff_left hk.ne').mp
    apply Nat.le_of_mul_le_mul_right _ ha
    calc
      _ ≤ _ := center_power k h
      _ ≤ _ := Nat.mul_le_mul_left _ hp
      _ = _ := by rw [mul_pow]; ring
  unfold center
  omega

theorem small (hk : 3 ≤ k) (hd : d = a + b + k + 1) (hg : k ^ 2 ≤ d)
    (hp : prodI (n + d) k * prodI a k = prodI n k * prodI b k)
    (hu : prodI b k ≤ 4 ^ k * prodI a k) :
    a + k ≤ b ∧ b < k ^ 2 ∧ 8 * d < 5 * (2 * k ^ 2 + k + 1) := by
  have ht : 4 * (2 * a + k + 1) < 2 * k ^ 2 + k + 1 :=
    lt_of_not_ge fun hv => ShiftBarrier.forbid hk hd hg hv n hp
  have hh := compare (by omega) hu
  unfold center at hh
  have : 3 * k ≤ k ^ 2 := by nlinarith
  omega

theorem separate (hk : 3 ≤ k) (hd : d = a + b + k + 1)
    (hg : 5 * (2 * k ^ 2 + k + 1) ≤ 8 * d) (ha : 0 < A) (hu : B ≤ 4 ^ k * A)
    (h : prodI (n + d) k * A = prodI n k * B) :
    prodI b k * A ≠ prodI a k * B := by
  intro he
  have hp : prodI (n + d) k * prodI a k = prodI n k * prodI b k := by
    apply Nat.eq_of_mul_eq_mul_right ha
    rw [mul_right_comm,h,mul_assoc (prodI n k) (prodI b k),he]
    ring
  have hb : prodI b k ≤ 4 ^ k * prodI a k := by
    apply Nat.le_of_mul_le_mul_right _ ha
    rw [he,mul_right_comm (4 ^ k),mul_comm (4 ^ k * A)]
    exact Nat.mul_le_mul_left _ hu
  exact (small hk hd (by omega) hp hb).2.2.not_ge hg

theorem unique (hk : 3 ≤ k) (hd : d = a + b + k + 1)
    (hg : 5 * (2 * k ^ 2 + k + 1) ≤ 8 * d)
    (hc : lcmInterval (n + d) k = lcmInterval n k) :
    prodI b k * coef n (n + d) k ≠ prodI a k * coef (n + d) n k := by
  have hv := ((dvd_mul_left _ _).trans
    (ShiftRatio.squeeze n k (by omega : 0 < d) (by omega))).trans
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
  have hb := (Nat.le_of_dvd (Nat.lcmUpto_pos k) hv).trans (lcmUpto_le_four_pow k)
  exact separate hk hd hg (coef_pos _ _ _) (hb.trans (Nat.le_mul_of_pos_right _ (coef_pos _ _ _)))
    ((exact_ratio _ _ _).mp hc)

end Erdos677.ShiftTwin
