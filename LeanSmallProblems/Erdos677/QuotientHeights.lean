module

public import LeanSmallProblems.Erdos677.QuadraticMean
public import LeanSmallProblems.Erdos677.Alignment

/-!
# 只取右段节点所需的两侧高度

对任意 m ≥ n+k，右段有 (2(m+k)/k)^k / 2 的下界，
左段有 (2m/k)^(2k) 的上界。估计不要求两段最小公倍数有整除关系。
-/

@[expose] public section
namespace Erdos677.QuotientHeights
open Finset Literature Period
open scoped Nat

variable {k n m : ℕ}

theorem compare {a b u v : ℕ} (k : ℕ)
    (h : ∀ i ∈ Ioc 0 k, u * (a + i) ≤ v * (b + i)) :
    u ^ k * (a + k).choose k ≤ v ^ k * (b + k).choose k := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos k)
  rw [mul_left_comm,mul_left_comm (k !) (v ^ k),← prodI_eq_factorial_mul_choose,
    ← prodI_eq_factorial_mul_choose,← consecutive,← consecutive]
  have ht := Finset.prod_le_prod (s := Ioc 0 k) (f := fun i => u * (a + i))
    (g := fun i => v * (b + i)) h
  simpa only [prod_mul_distrib,prod_const,Nat.card_Ioc,Nat.sub_zero] using ht

theorem central (hk : 0 < k) (hm : k ≤ m) :
    (2 * (m + k)) ^ k ≤ 2 * lcmInterval m k * k ^ k := by
  have h := compare (a := k) (b := m) (u := m + k) (v := 2 * k) k (fun i hi => by
    have hu := (mem_Ioc.mp hi).2
    nlinarith [
      Nat.mul_le_mul_left (m-k) hu, congrArg (· * i) (Nat.sub_add_cancel hm),
      congrArg (· * k) (Nat.sub_add_cancel hm)])
  rw [← two_mul,← Nat.centralBinom_eq_two_mul_choose] at h
  obtain ⟨t,ht,_,he⟩ := Cross.scale hk m
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ k by positivity)
  calc
    _ = (m+k)^k * 4^k := by rw [show 4 = 2 * 2 by decide,mul_pow,mul_pow]; ring
    _ ≤ (m+k)^k * (2 * k * k.centralBinom) :=
      Nat.mul_le_mul_left _ (Nat.four_pow_le_two_mul_self_mul_centralBinom k hk)
    _ = 2 * k * ((m+k)^k * k.centralBinom) := by ring
    _ ≤ 2 * k * ((2*k)^k * (m+k).choose k) := Nat.mul_le_mul_left _ h
    _ = 2^k * (2 * (k * (m+k).choose k) * k^k) := by rw [mul_pow]; ring
    _ ≤ _ := by
      rw [he]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ ht)))

theorem first (hk : 0 < k) (hn : n ≤ k) : 2 ^ n * k ^ k ≤ (n + k) ^ k := by
  let u (i : ℕ) := k * (if i ≤ n then 2 else 1)
  have hs : {i ∈ Ioc 0 k | i ≤ n} = Ioc 0 n := by
    ext i; simp only [mem_filter,mem_Ioc]; omega
  have he : ∑ i ∈ Ioc 0 k, u i = k * (n + k) := by
    have h (i : ℕ) : u i = k * ((if i ≤ n then 1 else 0) + 1) := by
      unfold u; split <;> norm_num
    simp only [h,← mul_sum,sum_add_distrib,sum_boole,hs,Nat.card_Ioc,Nat.sub_zero,sum_const,
      smul_eq_mul,mul_one,Nat.cast_id]
  have hh := RatioGap.adj_am hk u he
  unfold u at hh
  rw [prod_mul_distrib,prod_const,← prod_filter,hs,prod_const,Nat.card_Ioc,Nat.card_Ioc,
    Nat.sub_zero,Nat.sub_zero,mul_comm] at hh
  exact hh

theorem near (hk : 0 < k) (hn : n ≤ k) :
    lcmInterval n k * (k ^ k) ^ 2 ≤ ((2 * (n + k)) ^ k) ^ 2 := by
  have hd : lcmInterval n k ∣ Nat.lcmUpto (n + k) := by
    apply Finset.lcm_dvd
    intro i hi
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hi
    exact Cross.upto (by omega : 0 < i) hr
  calc
    _ ≤ 4 ^ (n+k) * (k^k)^2 :=
      Nat.mul_le_mul_right _ ((Nat.le_of_dvd (Nat.lcmUpto_pos _) hd).trans (lcmUpto_le_four_pow _))
    _ = (2 ^ k * (2 ^ n * k ^ k)) ^ 2 := by
      rw [show 4 = 2^2 by decide,← pow_mul,mul_comm 2 (n+k),pow_mul,pow_add]; ring
    _ ≤ _ := by rw [mul_pow 2 (n+k)]; gcongr; exact first hk hn


theorem bound (n k : ℕ) :
    lcmInterval n k ≤ 4 ^ k * (n + k).choose k := by
  have h₀ := recover 0 k
  rw [lcmInterval_zero_eq_lcmUpto,prodI_eq_factorial_mul_choose,zero_add,Nat.choose_self,
    mul_one] at h₀
  apply Nat.le_of_mul_le_mul_left _ (loss_pos 0 k)
  calc
    _ ≤ loss n k * lcmInterval n k := Nat.mul_le_mul_right _
      (Nat.le_of_dvd (loss_pos _ _) (Alignment.minimal_loss _ _))
    _ = loss 0 k * Nat.lcmUpto k * (n+k).choose k := by
      rw [recover,h₀,prodI_eq_factorial_mul_choose]
    _ ≤ _ := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (lcmUpto_le_four_pow k))

theorem far (hn : k ≤ n) :
    lcmInterval n k * (k ^ k) ^ 2 ≤ ((2 * (n + k)) ^ k) ^ 2 := by
  have hp := compare (a := n) (b := k) (u := (2*k)^2) (v := (n+k)^2) k (fun i _ => by
    have hu := Nat.mul_le_mul_right i (Nat.pow_le_pow_left (by omega : 2*k ≤ n+k) 2)
    have hv := mul_le_mul_of_nonneg_right
      (show 4 * k * n ≤ (n+k)^2 by zify; nlinarith [sq_nonneg ((n : ℤ) - k)]) (Nat.zero_le k)
    linarith)
  rw [← two_mul,← Nat.centralBinom_eq_two_mul_choose] at hp
  calc
    _ ≤ 4 ^ k * (n+k).choose k * (k ^ k) ^ 2 := Nat.mul_le_mul_right _ (bound _ _)
    _ = ((2*k)^2)^k * (n+k).choose k := by
      rw [show 4 = 2^2 by decide,← pow_mul,← pow_mul (2*k),mul_pow,
        ← pow_mul k,mul_comm k 2]; ring
    _ ≤ ((n+k)^2)^k * 4^k := hp.trans (Nat.mul_le_mul_left _
      (Nat.centralBinom_le_four_pow k))
    _ = _ := by
      rw [show 4 = 2^2 by decide,← pow_mul,← pow_mul,← pow_mul,mul_comm k 2,mul_pow]; ring

theorem upper (hk : 0 < k) (hm : n + k ≤ m) :
    lcmInterval n k * (k ^ k) ^ 2 ≤ ((2 * m) ^ k) ^ 2 := by
  apply le_trans (b := ((2 * (n + k)) ^ k) ^ 2)
  · rcases le_total n k with hn|hn
    · exact near hk hn
    · exact far hn
  gcongr

end Erdos677.QuotientHeights
