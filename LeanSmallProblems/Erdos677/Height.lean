module

public import LeanSmallProblems.Erdos677.Shadow

/-!
# 全表大小条件把两个起点限制在一个周期内

用二项式系数的平方和控制最小公倍数。推导不依赖猜想或格子检验。
-/

@[expose] public section
namespace Erdos677.Height
open Finset Signal Period Packets
open scoped Nat

lemma scaled_lcm {k c : ℕ} (hk : 0 < k) (hc : c ≤ 3) (hl : c ≤ k + 1) :
    c * Nat.lcmUpto k ≤ (2 * k).choose k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases ho : k ≤ 2
    · rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
      · exact (Nat.mul_le_mul_right _ hl).trans (by decide)
      · exact (Nat.mul_le_mul_right _ hc).trans (by decide)
    have hh := Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _)
      (Nat.choose_pos (Nat.div_le_self k 2))) (lcmUpto_dvd_lcmUpto_half_mul_choose k)
    have ht := ih ((k+1)/2) (by omega) (by omega) (by omega)
    have h₀ := Nat.mul_le_mul_left c hh
    rw [← mul_assoc] at h₀
    apply h₀.trans
    have h₀ := Nat.mul_le_mul_right (k.choose (k/2)) ht
    apply h₀.trans
    rw [← Nat.sum_range_choose_sq k]
    rcases Nat.even_or_odd k with ⟨a,ha⟩|⟨a,ha⟩
    · rw [show (k+1)/2 = a by omega,show k/2 = a by omega,show 2*a = k by omega,← sq]
      exact single_le_sum (f := fun i ↦ k.choose i ^ 2) (fun _ _ ↦ Nat.zero_le _)
        (mem_range.mpr (by omega))
    · rw [show (k+1)/2 = a+1 by omega,show k/2 = a by omega,show 2*(a+1) = k+1 by omega,
        Nat.choose_succ_succ,Nat.choose_symm_of_eq_add (show k = a+1+a by omega)]
      have hs : ({a,a+1} : Finset ℕ) ⊆ range (k+1) := by
        intro i hi
        simp only [mem_insert,mem_singleton] at hi
        exact mem_range.mpr (by omega)
      have hl := sum_le_sum_of_subset_of_nonneg (f := fun i ↦ k.choose i ^ 2) hs
        (fun _ _ _ ↦ Nat.zero_le _)
      rw [sum_insert (by simp),sum_singleton,
        Nat.choose_symm_of_eq_add (show k = a+1+a by omega)] at hl
      convert hl using 1; ring

lemma double_lcm {k : ℕ} (hk : 0 < k) :
    2 * Nat.lcmUpto k ≤ (2 * k).choose k := scaled_lcm hk (by decide) (by omega)

lemma central {k m : ℕ} (hk : 0 < k) (hm : k ≤ m) :
    Nat.lcmUpto k ≤ (m + k - 1).choose (k-1) := by
  apply le_trans _ (Nat.choose_le_choose (k-1) (show 2*k-1 ≤ m+k-1 by omega))
  have he : (2*k).choose k = 2 * (2*k-1).choose (k-1) := by
    have h := Nat.choose_succ_succ (2*k-1) (k-1)
    rw [show (2*k-1).succ = 2*k by omega,show (k-1).succ = k by omega,
      Nat.choose_symm_of_eq_add (show 2*k-1 = k+(k-1) by omega)] at h
    rw [two_mul ((2*k-1).choose (k-1))]
    exact h
  exact Nat.le_of_mul_le_mul_left ((double_lcm hk).trans_eq he) (by decide : 0 < 2)

theorem factor (m : ℕ) {k : ℕ} (hk : 0 < k) :
    prodI m k = (k - 1)! * ((m+k) * (m+k-1).choose (k-1)) := by
  have h := Nat.add_one_mul_choose_eq (m+k-1) (k-1)
  rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel hk] at h
  have hf := Nat.factorial_succ (k-1)
  rw [Nat.sub_add_cancel hk] at hf
  rw [prodI_eq_factorial_mul_choose,hf,h]
  ring

/-- 即使没有通过任何局部检验，满足全表大小条件的起点已是标准代表元。 -/
theorem period_bound {m k W : ℕ} (hk : 0 < k) (hm : k ≤ m)
    (hl : prodI m k ≤ (k - 1)! * W * Nat.lcmUpto k) :
    m+k ≤ W := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.lcmUpto_pos k)
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos (k-1))
  rw [factor m hk,mul_assoc] at hl
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (central hk hm))).trans hl

end Erdos677.Height
