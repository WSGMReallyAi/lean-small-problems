module

public import LeanSmallProblems.Erdos677.LeadPrice

/-!
# 全表大小和首项成本

任何正阶数都给出同一个判别。允许将代价再乘一个介于 1 和 k 之间的整数。
这里只判定一个输入，不假设所有输入的判定均为不等。
-/

@[expose] public section
namespace Erdos677.LeadStop
open Finset Packets Period PeakUnit Alignment.Sieve LeadPrice
open scoped Nat

variable {m n k r u : ℕ}

theorem low (hk : 0 < k) (hm : n + k ≤ m)
    (ha : prodI m k ≤ (k - 1)! * common m n k)
    (hne : lcmInterval m k ≠ lcmInterval n k) (hr : 0 < r) :
    k * price (JetStopping.mass m n k) (defect m n k) r < Nat.lcmUpto k := by
  have hp : 0 < JetStopping.mass m n k := prod_pos fun _ hz => packet_pos m n k hz
  have hd : price (JetStopping.mass m n k) (defect m n k) r ∣ defect m n k := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    rw [next hp]
    exact (Nat.gcd_dvd_right _ _).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
  by_contra! h
  have hu := HeightProbe.dist_lt hk hm (D := 1) (by simpa using ha)
    (Q := price (JetStopping.mass m n k) (defect m n k) r) (by simpa using h)
  exact hne (HeightProbe.dist_zero_iff.mp (Nat.eq_zero_of_dvd_of_lt hd hu))

theorem boundary (hk : 0 < k) (hm : n + k ≤ m)
    (ha : prodI m k ≤ (k - 1)! * common m n k)
    (hb : Nat.lcmUpto k ≤ JetStopping.mass m n k)
    (hr : 0 < r) (hp : 0 < u) (hu : u ≤ k) :
    u * price (JetStopping.mass m n k) (defect m n k) r < JetStopping.mass m n k ↔
      lcmInterval m k ≠ lcmInterval n k := by
  constructor
  · intro h he
    have ht : 0 < JetStopping.mass m n k := prod_pos fun _ hz => packet_pos m n k hz
    have hd : defect m n k = 0 := HeightProbe.dist_zero_iff.mpr he
    rw [(full ht).mpr (hd.symm ▸ dvd_zero _)] at h
    exact (Nat.not_lt_of_ge (Nat.le_mul_of_pos_left _ hp)) h
  intro he
  exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_right _ hu) (low hk hm ha he hr)) hb

theorem large (hk : 0 < k) (hm : n + k ≤ m)
    (ha : prodI m k ≤ (k - 1)! * common m n k)
    (hb : 7 * k ≤ m ∨
      Nat.lcmUpto k ^ 2 ≤ 8 ^ k ∧
        Nat.lcmUpto ((m + k) / 2) ^ 2 ≤ 8 ^ ((m + k) / 2)) :
    Nat.lcmUpto k ≤ JetStopping.mass m n k := by
  suffices h : Nat.lcmUpto k ^ 2 ≤ common m n k by
    rw [← PeakFamily.total, ← JetStopping.mass, sq] at h
    exact Nat.le_of_mul_le_mul_left h (Nat.lcmUpto_pos _)
  by_cases ht : k < 4
  · have h := (Nat.mul_le_mul_left k (Nat.choose_le_choose k (by omega : 2 * k ≤ m + k))).trans
      (JetFirst.floor hk ha)
    rw [← Nat.centralBinom] at h
    have hu := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.lcmUpto_dvd_factorial k)
    apply (Nat.pow_le_pow_left hu 2).trans
    apply le_trans _ h
    have hc : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hc with rfl | rfl | rfl <;> decide
  rcases hb with hh | ⟨hl,hc⟩
  · apply JetFirst.large (by omega) hm ha (a := 4 * k) (by omega)
    rw [Nat.mul_div_cancel _ hk]
    exact (Nat.pow_le_pow_left (lcmUpto_le_four_pow _) 2).trans
      (by rw [← pow_mul, mul_comm k, pow_mul]; exact le_rfl)
  have hh := JetFirst.far (by omega) hm ha hc
  exact JetFirst.large (by omega) hm ha (a := 2 * k) (by omega)
    (by rwa [Nat.mul_div_cancel _ hk])

theorem uniform (hk : 0 < k) (hm : n + k ≤ m)
    (ha : prodI m k ≤ (k - 1)! * common m n k)
    (hb : 7 * k ≤ m ∨
      Nat.lcmUpto k ^ 2 ≤ 8 ^ k ∧
        Nat.lcmUpto ((m + k) / 2) ^ 2 ≤ 8 ^ ((m + k) / 2))
    (hr : 0 < r) (hp : 0 < u) (hu : u ≤ k) :
    u * (∏ z ∈ grid k, price (packet m n k z) (defect m n k) r) < JetStopping.mass m n k ↔
      lcmInterval m k ≠ lcmInterval n k := by
  rw [all_orders]
  exact boundary hk hm ha (large hk hm ha hb) hr hp hu

end Erdos677.LeadStop
