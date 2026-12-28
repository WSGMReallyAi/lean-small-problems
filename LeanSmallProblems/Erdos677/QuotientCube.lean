module

public import LeanSmallProblems.Erdos677.QuotientBudget
public import LeanSmallProblems.Erdos677.QuotientHeights

/-!
# 三项足以从右段恢复两段比较

三次距离积在右段取最小公倍数，超过分母代价乘两侧任一最小公倍数。
-/

@[expose] public section
namespace Erdos677.QuotientCube
open QuotientHeights QuotientBudget
open scoped Nat

variable {m n k : ℕ}

theorem upto (hk : 0 < k) : 4 * Nat.lcmUpto k ≤ 4 ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases he : k = 1
    · rw [he]; decide
    have hC : k.choose (k / 2) ≤ 4 ^ (k / 2) := by
      rcases Nat.even_or_odd k with ⟨u,hu⟩ | ⟨u,hu⟩
      · rw [hu,show (u + u) / 2 = u by omega,show u + u = 2 * u by omega]
        exact Nat.centralBinom_le_four_pow u
      rw [hu,show (2 * u + 1) / 2 = u by omega]
      exact Nat.choose_middle_le_pow u
    have hd := Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _)
      (Nat.choose_pos (Nat.div_le_self _ _))) (lcmUpto_dvd_lcmUpto_half_mul_choose k)
    apply (Nat.mul_le_mul_left 4 hd).trans
    rw [← mul_assoc]
    apply (Nat.mul_le_mul (ih ((k+1)/2) (by omega) (by omega)) hC).trans
    rw [← pow_add,show (k + 1) / 2 + k / 2 = k by omega]

theorem budget (hk : 0 < k) : 8 * scale k 3 ≤ 13 ^ k := by
  by_cases he : k = 1
  · rw [he]; decide
  have h : 8 * scale k 3 ≤ 4 ^ (k / 1 + k / 2 + k / 3) := by
    simp only [scale,one_mul,pow_add]
    apply le_trans _ (Nat.mul_le_mul (Nat.mul_le_mul
      (upto (by omega : 0 < k / 1)) (upto (by omega : 0 < k / 2))) (lcmUpto_le_four_pow _))
    linarith [Nat.zero_le ((k / 1).lcmUpto * (k / 2).lcmUpto * (k / 3).lcmUpto)]
  apply h.trans
  apply (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
  rw [← pow_mul,← pow_mul, mul_comm k 6,pow_mul 13]
  apply le_trans (b := (4 ^ 11) ^ k)
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.pow_le_pow_left (by decide) _

theorem strict (hk : 0 < k) (m : ℕ) :
    13 * (2 * m) ^ 2 * k < (2 * (m + k)) ^ 3 := by
  zify at *
  have hh := mul_nonneg (sq_nonneg ((m : ℤ) - 2 * k))
    (show 0 ≤ 2 * (m : ℤ) + k by omega)
  have hm := mul_nonneg (sq_nonneg (m : ℤ)) (show 0 ≤ (k : ℤ) by omega)
  have hp := mul_pos (show 0 < (k : ℤ) by omega)
    (sq_pos_of_pos (show 0 < (k : ℤ) by omega))
  nlinarith [show 0 ≤ (m : ℤ) by omega]

theorem lower (hk : 0 < k) (hm : k ≤ m) : 4 ^ k ≤ 2 * lcmInterval m k := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < k ^ k by positivity)
  rw [← mul_pow]
  exact (Nat.pow_le_pow_left (by omega : 4 * k ≤ 2 * (m + k)) k).trans (central hk hm)

theorem right (hk : 0 < k) (hm : k ≤ m) :
    scale k 3 * lcmInterval m k < lcmInterval m k ^ 3 := by
  have ht : 8 * scale k 3 < (2 * lcmInterval m k)^2 := by
    apply (budget hk).trans_lt
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_left (lower hk hm) 2)
    rw [← pow_mul,mul_comm k,pow_mul]
    exact Nat.pow_lt_pow_left (by decide) hk.ne'
  have hh : scale k 3 < lcmInterval m k ^ 2 := by linarith
  rw [pow_succ]
  exact Nat.mul_lt_mul_of_pos_right hh (lcmInterval_pos _ _)

theorem left (hk : 0 < k) (hm : n + k ≤ m) :
    scale k 3 * lcmInterval n k < lcmInterval m k ^ 3 := by
  have h₁ := upper hk hm
  have h₂ := central hk (by omega : k ≤ m)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 8 * (k ^ k) ^ 3 by omega)
  calc
    _ = (8 * scale k 3) * (lcmInterval n k * (k^k)^2) * (k^k) := by ring
    _ ≤ 13^k * ((2*m)^k)^2 * (k^k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (budget hk) h₁)
    _ = (13 * (2*m)^2 * k) ^ k := by
      rw [mul_pow (13 * (2*m)^2),mul_pow 13,← pow_mul (2*m),← pow_mul (2*m),mul_comm k 2]
    _ < ((2*(m+k))^3)^k := Nat.pow_lt_pow_left (strict hk m) hk.ne'
    _ = ((2*(m+k))^k)^3 := by rw [← pow_mul,mul_comm 3, pow_mul]
    _ ≤ (2 * lcmInterval m k * k^k)^3 := Nat.pow_le_pow_left h₂ _
    _ = _ := by ring

end Erdos677.QuotientCube
