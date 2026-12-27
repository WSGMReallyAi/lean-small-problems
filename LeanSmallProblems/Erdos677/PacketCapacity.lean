module

public import LeanSmallProblems.Erdos677.Packets

/-!
# 单格上界对所有行列割的共同约束

给定逐格上界 B 和一个全表大小条件，直接推出 q 重匹配所需的每个割条件。
-/

@[expose] public section
namespace Erdos677.PacketCapacity
open Finset Packets
open scoped Nat

variable {m n k q B : ℕ} {A D : Finset ℕ}

/-- 删去 A 中各行、D 中各列后剩下的矩形。 -/
def rect (k : ℕ) (A D : Finset ℕ) := (Ioc 0 k \ A) ×ˢ (Ioc 0 k \ D)

theorem outside (hm : n + k ≤ m) (ha : A ⊆ Ioc 0 k) (hd : D ⊆ Ioc 0 k) :
    (∏ z ∈ grid k \ rect k A D, packet m n k z) ≤ (m + k) ^ (#A + #D) := by
  have hp (a : ℕ) (I : Finset ℕ) (hi : I ⊆ Ioc 0 k) :
      0 < ∏ i ∈ I, (a + i) := by
    apply prod_pos
    intro i hx
    have := (mem_Ioc.mp (hi hx)).1
    omega
  have h : (∏ z ∈ grid k \ rect k A D, packet m n k z) ∣
      (∏ i ∈ A, (m + i)) * ∏ j ∈ D, (n + j) := by
    apply product_dvd le_rfl sdiff_subset
    intro z hz
    obtain ⟨hz,ho⟩ := mem_sdiff.mp hz
    obtain ⟨hi,hj⟩ := mem_product.mp hz
    apply (packet_dvd _ _ _ _).trans
    by_cases hx : z.1 ∈ A
    · exact (Nat.gcd_dvd_left _ _).trans
        (dvd_mul_of_dvd_left (dvd_prod_of_mem (fun i ↦ m + i) hx) _)
    · have hy : z.2 ∈ D := by
        by_contra he
        exact ho (mem_product.mpr ⟨mem_sdiff.mpr ⟨hi,hx⟩,mem_sdiff.mpr ⟨hj,he⟩⟩)
      exact (Nat.gcd_dvd_right _ _).trans
        (dvd_mul_of_dvd_right (dvd_prod_of_mem (fun j ↦ n + j) hy) _)
  refine (Nat.le_of_dvd (Nat.mul_pos (hp m A ha) (hp n D hd)) h).trans ?_
  rw [pow_add]
  apply Nat.mul_le_mul
  · exact prod_le_pow_card _ _ _ fun i hi ↦ Nat.add_le_add_left (mem_Ioc.mp (ha hi)).2 _
  · apply prod_le_pow_card
    intro j hj
    have := (mem_Ioc.mp (hd hj)).2
    omega

/-- 统一的严格高度条件蕴含所有正缺额割的边数下界。 -/
theorem capacity (hm : n + k ≤ m) (hdiv : lcmInterval m k ∣ lcmInterval n k)
    (ha : A ⊆ Ioc 0 k) (hd : D ⊆ Ioc 0 k) (he : #A + #D < k)
    (hb : 0 < B) (hcell : ∀ z ∈ rect k A D, packet m n k z ≤ B)
    (hq : B ^ q ≤ m + k)
    (ht : (k - 1)! * Nat.lcmUpto k * (m + k) ^ (k - 1) * B ^ q < (m + 1) ^ k) :
    q * (k - (#A + #D)) <
      #((rect k A D).filter fun z ↦ 1 < packet m n k z) := by
  let R := rect k A D
  let e := #A + #D
  have hr : R ⊆ grid k := product_subset_product sdiff_subset sdiff_subset
  by_contra! hn
  have hi : (∏ z ∈ R, packet m n k z) ≤ B ^ (q * (k - e)) := by
    calc
      _ ≤ ∏ z ∈ R, (if 1 < packet m n k z then B else 1) := by
        apply prod_le_prod
        intro z hz
        split
        · exact hcell z hz
        · omega
      _ ≤ _ := by
        rw [← prod_filter,prod_const]
        exact Nat.pow_le_pow_right hb hn
  have hk : 0 < k := by omega
  have hs := mass k hk hdiv
  rw [← prod_sdiff hr] at hs
  apply ht.not_ge
  refine hs.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul (outside hm ha hd) hi)).trans ?_)
  rw [mul_assoc ((k - 1)! * Nat.lcmUpto k)]
  apply Nat.mul_le_mul_left
  change (m + k) ^ e * B ^ (q * (k - e)) ≤ _
  rw [pow_mul, show k - e = k - 1 - e + 1 by unfold e; omega, pow_succ, ← mul_assoc]
  apply Nat.mul_le_mul_right
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq (k - 1 - e))).trans
  rw [← pow_add, show e + (k - 1 - e) = k - 1 by unfold e; omega]

/-- 预删集可以随所有读数而定，只计入落在该割上的非平凡格。 -/
theorem after_deletion {b : ℕ} (E : Finset (ℕ × ℕ))
    (hbq : b ≤ q)
    (hm : n + k ≤ m) (hdiv : lcmInterval m k ∣ lcmInterval n k)
    (ha : A ⊆ Ioc 0 k) (hd : D ⊆ Ioc 0 k) (he : #A + #D < k)
    (hb : 0 < B) (hcell : ∀ z ∈ rect k A D, packet m n k z ≤ B)
    (hq : B ^ q ≤ m + k)
    (ht : (k - 1)! * Nat.lcmUpto k * (m + k) ^ (k - 1) * B ^ q < (m + 1) ^ k)
    (hdel : #(((rect k A D).filter fun z ↦ 1 < packet m n k z) ∩ E) ≤
        b * (k - (#A + #D))) :
    (q - b) * (k - (#A + #D)) <
      #(((rect k A D).filter fun z ↦ 1 < packet m n k z) \ E) := by
  have h := capacity hm hdiv ha hd he hb hcell hq ht
  have hsum := card_sdiff_add_card_inter
    ((rect k A D).filter fun z ↦ 1 < packet m n k z) E
  have hle := Nat.mul_le_mul_right (k - (#A + #D)) hbq
  rw [Nat.sub_mul]
  omega

end Erdos677.PacketCapacity
