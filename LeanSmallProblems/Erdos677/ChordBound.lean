module

public import LeanSmallProblems.Erdos677.QuadraticLock

/-!
# 配对倒数的弦线界

将每个倒数替换成端点连线上的值。直接交叉相乘，最后一次使用整数
算术几何均值不等式，得到连续乘积比的上界。
-/

@[expose] public section
namespace Erdos677.RatioGap
open Finset

variable {m n k : ℕ}

private lemma shift_pair (hm : n ≤ m) {i : ℕ} (hi : i ∈ Ioc 0 k) :
    adjPair m k i = adjPair n k i + 3 * (center m k ^ 2 - center n k ^ 2) := by
  have hw := Nat.pow_le_pow_left (show center n k ≤ center m k by unfold center; omega) 2
  rw [Nat.mul_sub,← Nat.add_sub_assoc (Nat.mul_le_mul_left _ hw),
    eq_comm,Nat.sub_eq_iff_eq_add (by have := Nat.mul_le_mul_left 3 hw; omega)]
  have hh : i + (k+1-i) = k+1 := by have := mem_Ioc.mp hi; omega
  unfold adjPair center
  linarith only [congrArg (fun a ↦ m * a) hh,congrArg (fun a ↦ n * a) hh]

theorem chord_bound (hk : 0 < k) (hm : n ≤ m) :
    let Z := 3 * center n k ^ 2 * floorSq n k
    let W := center m k ^ 2 - center n k ^ 2
    let U := 3 * floorSq n k + (k ^ 2 - 1)
    prodI m k ^ 2 * Z ^ k ≤ prodI n k ^ 2 * (Z + W * U) ^ k := by
  intro Z W U
  let a i := 3 * center n k ^ 2 - adjPair n k i
  have ha (i) (hi : i ∈ Ioc 0 k) : adjPair n k i + a i = 3 * center n k ^ 2 := by
    apply Nat.add_sub_of_le
    apply (adjPair_bounds n hi).2.trans
    rw [← mul_add,floorSq,Nat.sub_add_cancel (Nat.pow_le_pow_left (by unfold center; omega) 2)]
  have hs : ∑ i ∈ Ioc 0 k, a i = k * (k ^ 2 - 1) := by
    have h₁ := sum_congr (s₁ := Ioc 0 k) rfl ha
    rw [sum_add_distrib,adjPair_sum n hk,sum_const,smul_eq_mul,Nat.card_Ioc,Nat.sub_zero] at h₁
    rw [← adj_add n k,mul_add] at h₁
    exact Nat.add_left_cancel h₁
  let u i := Z + W * (3 * floorSq n k + a i)
  have hu : ∑ i ∈ Ioc 0 k, u i = k * (Z + W * U) := by
    unfold u U
    rw [sum_add_distrib,sum_const,← mul_sum,sum_add_distrib,hs,sum_const,
      smul_eq_mul,smul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
    ring
  have hv (i) (hi : i ∈ Ioc 0 k) : adjPair m k i * Z ≤ adjPair n k i * u i := by
    have ht : 3 * Z ≤ adjPair n k i * (3 * floorSq n k + a i) := by
      unfold Z
      rw [← ha i hi]
      linarith only [Nat.mul_le_mul_right (a i) (adjPair_bounds n hi).1]
    rw [shift_pair hm hi]
    change (adjPair n k i + 3 * W) * Z ≤ _
    unfold u
    linarith only [Nat.mul_le_mul_left W ht]
  have hp := prod_le_prod hv
  rw [prod_mul_distrib,prod_const,prod_mul_distrib,adjPair_prod,adjPair_prod,
    Nat.card_Ioc,Nat.sub_zero] at hp
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 12 ^ k by positivity)
  rw [← mul_assoc,← mul_assoc]
  exact hp.trans (Nat.mul_le_mul_left _ (adj_am hk u hu))

end Erdos677.RatioGap
