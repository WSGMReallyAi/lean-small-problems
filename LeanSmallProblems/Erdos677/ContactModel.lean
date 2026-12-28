module

public import LeanSmallProblems.Erdos677.ContactDense

/-!
# 同时满足所有次数幂界和两两互素性的抽象矩阵

该模型只测试幂界与互素性的信息量，不要求行积是连续整数。
同一张表通过全部阶数和全部格子子集的上界，甚至可把常数取为一。
-/

@[expose] public section
namespace Erdos677.ContactModel
open Finset
noncomputable section

variable {ι : Type*} {k N D H i j T : ℕ}

theorem cost {S : Finset ι} {e : ι → ℕ}
    (ht : (∑ z ∈ S, e z) < ∑ b ∈ range k, (D + 1 - b)) :
    (∑ z ∈ S, e z) ≤ k * D := by
  cases k with
  | zero => simp at ht
  | succ k =>
    rw [sum_range_succ'] at ht
    have h : (∑ i ∈ range k, (D + 1 - (i+1))) ≤ k * D :=
      (sum_le_sum (g := fun _ => D) (fun i _ =>
        (by omega))).trans (by simp)
    rw [Nat.succ_mul]
    omega

theorem all {u : ι → ℕ} (hp : 0 < T) (hu : ∀ i, u i ≤ T)
    (S : Finset ι) (e : ι → ℕ) (ht : (∑ z ∈ S, e z) < ∑ b ∈ range k, (D + 1 - b)) :
    (∏ z ∈ S, (u z) ^ (e z)) ≤ (T ^ k) ^ D := by
  rw [← pow_mul]
  exact (prod_le_prod (fun z _ => Nat.pow_le_pow_left (hu z) (e z))).trans
    (by rw [prod_pow_eq_pow_sum]; exact Nat.pow_le_pow_right hp (cost ht))

def entry (N H i : ℕ) := 1 + Nat.lcmUpto N * (H+i)

lemma pair (hi : i < j) (hj : j ≤ N) : (entry N H i).Coprime (entry N H j) := by
  let L := Nat.lcmUpto N
  have hc : (entry N H i).Coprime L := (Nat.coprime_add_mul_left_left ..).mpr
    (Nat.coprime_one_left _)
  have hq : j-i ∣ L := Cross.upto (by omega) (by omega)
  have ht := hc.mul_right (hc.of_dvd_right hq)
  have he : entry N H j = entry N H i + L * (j-i) := by
    unfold entry L
    rw [add_assoc,← mul_add,add_assoc,Nat.add_sub_of_le hi.le]
  rw [he,Nat.coprime_self_add_right]
  exact ht

/-- N 可以是 k²。每个条目到最大尺度 T 的距离有与 H 无关的界。 -/
theorem example_family (k H : ℕ) (ι : Type*) [Fintype ι] :
    ∃ T : ℕ, ∃ u : ι → ℕ, H < T ∧
      (∀ i, H < u i ∧ u i ≤ T ∧ T ≤ u i + Nat.lcmUpto (Fintype.card ι) * Fintype.card ι) ∧
      (∀ i j, i ≠ j → (u i).Coprime (u j)) ∧
      ∀ (D : ℕ) (S : Finset ι) (e : ι → ℕ),
        (∑ z ∈ S, e z) < (∑ b ∈ range k, (D + 1 - b)) →
          (∏ z ∈ S, u z ^ e z) ≤ (T ^ k) ^ D := by
  let N := Fintype.card ι
  let f := Fintype.equivFin ι
  let T := entry N H N
  let u (i : ι) := entry N H (f i).val
  have hm (t : ℕ) : H < entry N H t := by
    have := Nat.le_mul_of_pos_left (H+t) (Nat.lcmUpto_pos N)
    unfold entry
    omega
  have hu (i : ι) : u i ≤ T := by
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (f i).isLt.le H)) 1
  refine ⟨T,u,hm _,fun i => ⟨hm _,hu i,?_⟩,?_,
    fun _ S e h => all (by have := hm N; unfold T; omega) hu S e h⟩
  · change entry N H N ≤ entry N H (f i).val + Nat.lcmUpto N * N
    unfold entry
    rw [mul_add,mul_add]
    omega
  intro i j hne
  rcases lt_or_gt_of_ne (show (f i).val ≠ (f j).val from
    fun h => hne (f.injective (Fin.ext h))) with h|h
  · exact pair h (f j).isLt.le
  exact (pair h (f i).isLt.le).symm

end
end Erdos677.ContactModel
