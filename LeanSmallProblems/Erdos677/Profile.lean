module

public import LeanSmallProblems.Erdos677.Families
public import LeanSmallProblems.Erdos677.Capacity
public import LeanSmallProblems.Erdos677.Interpolate

/-!
# Erdős 677 全矩阵任意消失阶与互补下界

各格的阶数可独立指定。只假设所需的非零整数证书，不假设其多项式构造。
-/

@[expose] public section
namespace Erdos677.MatrixLaw
open Finset Packets
open scoped Nat

variable {m n k B s D : ℕ} {S : Finset (ℕ × ℕ)}

theorem power_iff (hs : S ⊆ grid k) :
    S.lcm (cell m n) ^ s ∣ B ↔ ∀ z ∈ S, cell m n z ^ s ∣ B := by
  let x := lcmInterval m k
  have h (z) (hz : z ∈ S) : cell m n z ∣ x := by
    have := mem_Ioc.mp (mem_product.mp (hs hz)).1
    exact (Nat.gcd_dvd_left _ _).trans (dvd_lcmInterval (by omega) (by omega))
  have hh : Factors.capacity x (S.image (cell m n)) = S.lcm (cell m n) := by
    apply Nat.dvd_antisymm
    · apply Finset.lcm_dvd
      intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact (Nat.gcd_dvd_right _ _).trans (dvd_lcm hz)
    apply Finset.lcm_dvd
    intro z hz
    simpa only [Factors.capacity,Nat.gcd_eq_right (h z hz)] using
      (dvd_lcm (f := Nat.gcd x) (mem_image_of_mem (cell m n) hz))
  rw [← hh,Factors.power_iff (lcmInterval_pos m k)]
  constructor
  · intro hu z hz
    have hd := hu _ (mem_image_of_mem (cell m n) hz)
    rw [Nat.gcd_eq_right (h z hz)] at hd
    exact hd
  · intro hu y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    rw [Nat.gcd_eq_right (h z hz)]
    exact hu _ hz

def weightProd (m n k : ℕ) (e : ℕ × ℕ → ℕ) :=
  ∏ z ∈ grid k, packet m n k z ^ e z

def witness (m n k B D : ℕ) (e : ℕ × ℕ → ℕ) : Prop :=
  ∃ a : ℤ, a ≠ 0 ∧ a.natAbs ≤ B * m ^ D ∧
    ∀ z ∈ grid k, (cell m n z : ℤ) ^ e z ∣ a

theorem weighted {e : ℕ × ℕ → ℕ} (h : witness m n k B D e) :
    weightProd m n k e ≤ B * m ^ D := by
  obtain ⟨a,ha,hu,hd⟩ := h
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (orders_dvd le_rfl Subset.rfl e hd)).trans hu

theorem dual {e : ℕ × ℕ → ℕ} (hk : 0 < k) (hd : lcmInterval m k ∣ lcmInterval n k)
    (he : ∀ z ∈ grid k, e z ≤ s) (h : witness m n k B D (fun z ↦ s - e z)) :
    (m + 1) ^ (k * s) ≤ ((k - 1)! * Nat.lcmUpto k) ^ s * (B * m ^ D * weightProd m n k e) := by
  have key : weightProd m n k (fun z ↦ s - e z) * weightProd m n k e =
      (∏ z ∈ grid k, packet m n k z) ^ s := by
    unfold weightProd
    rw [← prod_mul_distrib,← prod_pow]
    exact prod_congr rfl fun z hz ↦ by rw [← pow_add,Nat.sub_add_cancel (he z hz)]
  have h₁ := Nat.pow_le_pow_left (Packets.mass k hk hd) s
  rw [mul_pow,← key] at h₁
  rw [pow_mul]
  exact h₁.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (weighted h)))

/-- 一个格集和补集分别提供证书，得到原始容量上界与约化乘积下界。 -/
theorem sandwich {D' : ℕ} (hk : 0 < k) (hd : lcmInterval m k ∣ lcmInterval n k)
    (hs : S ⊆ grid k)
    (hu : ∃ a : ℤ, a ≠ 0 ∧ a.natAbs ≤ B * m ^ D ∧ ∀ z ∈ S, cell m n z ^ s ∣ a.natAbs)
    (hl : ∃ a : ℤ, a ≠ 0 ∧ a.natAbs ≤ B * m ^ D' ∧
      ∀ z ∈ grid k \ S, (cell m n z : ℤ) ^ s ∣ a) :
    S.lcm (cell m n) ^ s ≤ B * m ^ D ∧
    (m + 1) ^ (k * s) ≤ ((k - 1)! * Nat.lcmUpto k) ^ s *
      (B * m ^ D' * Overlap.mass m n k S ^ s) := by
  obtain ⟨a,ha,hb,hc⟩ := hu
  obtain ⟨b,hp,hq,hr⟩ := hl
  refine ⟨(Nat.le_of_dvd (Int.natAbs_pos.mpr ha) ((power_iff hs).mpr hc)).trans hb,?_⟩
  have hh := Nat.pow_le_pow_left (Packets.mass k hk hd) s
  rw [mul_pow,← prod_sdiff (f := packet m n k) hs,mul_pow (∏ z ∈ grid k \ S, _)] at hh
  rw [pow_mul]
  exact hh.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (joint_bound le_rfl sdiff_subset hp hq hr)))

open Overlap
variable {I J : Finset ℕ}

def small (a k : ℕ) (I : Finset ℕ) := ∏ i ∈ I, (a + i).gcd (Nat.lcmUpto k)

/-- 对同一割，两个子乘积都有相同的内部乘积。 -/
theorem split_prod (hi : I ⊆ Ioc 0 k) (hj : J ⊆ Ioc 0 k)
    (he : lcmInterval m k = lcmInterval n k) :
    (∏ i ∈ I, (m + i)) = small m k I * Overlap.mass m n k ((I ×ˢ Ioc 0 k) \ (I ×ˢ J)) *
      Overlap.mass m n k (I ×ˢ J) ∧
    (∏ j ∈ J, (n + j)) = small n k J * Overlap.mass m n k ((Ioc 0 k ×ˢ J) \ (I ×ˢ J)) *
      Overlap.mass m n k (I ×ˢ J) := by
  unfold small Overlap.mass
  rw [mul_assoc,mul_assoc,prod_sdiff (product_subset_product (Subset.refl I) hj),
    prod_sdiff (product_subset_product hi (Subset.refl J))]
  constructor
  · rw [prod_product,← prod_mul_distrib]
    refine prod_congr rfl fun i hit ↦ ?_
    have e := (decompose (singleton_subset_iff.mpr (hi hit)) (Subset.refl (Ioc 0 k)) he).1
    simpa [block,Overlap.mass,prod_product] using e
  · rw [prod_product,prod_comm (s := Ioc 0 k),← prod_mul_distrib]
    refine prod_congr rfl fun j hjt ↦ ?_
    have e := (decompose (Subset.refl (Ioc 0 k)) (singleton_subset_iff.mpr (hj hjt)) he).2
    simpa [block,Overlap.mass,prod_product] using e

/-- 行数比列数多时，只用指定行的小因子，即能强制正向越界乘积。 -/
theorem imbalance (hi : I ⊆ Ioc 0 k) (hj : J ⊆ Ioc 0 k)
    (he : lcmInterval m k = lcmInterval n k) (hm : n + k ≤ m) (hc : #J ≤ #I) :
    (m + 1) ^ (#I - #J) ≤ small m k I * Overlap.mass m n k ((I ×ˢ Ioc 0 k) \ (I ×ˢ J)) := by
  obtain ⟨h₁,h₂⟩ := split_prod hi hj he
  have ha : (m + 1) ^ #I ≤ ∏ i ∈ I, (m + i) := by
    rw [← prod_const]
    exact prod_le_prod fun i h ↦ Nat.add_le_add_left (mem_Ioc.mp (hi h)).1 _
  have hb : Overlap.mass m n k (I ×ˢ J) ≤ (m + 1) ^ #J := by
    have hp : 0 < ∏ j ∈ J, (n + j) := prod_pos fun j h ↦ by have := mem_Ioc.mp (hj h); omega
    apply (Nat.le_of_dvd hp (h₂.symm ▸ dvd_mul_left _ _)).trans
    rw [← prod_const]
    exact prod_le_prod fun j h ↦ by have := mem_Ioc.mp (hj h); omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.succ_pos m) #J)
  rw [← pow_add,Nat.sub_add_cancel hc]
  exact (ha.trans_eq h₁).trans (Nat.mul_le_mul_left _ hb)

/-- 每个非空等势割都有严格的定向约束，即使两侧的低层素数幂不同。 -/
theorem balanced (hi : I ⊆ Ioc 0 k) (hj : J ⊆ Ioc 0 k)
    (he : lcmInterval m k = lcmInterval n k) (hm : n + k ≤ m) (hc : #J = #I)
    (hp : 0 < #I) :
    small n k J * Overlap.mass m n k ((Ioc 0 k ×ˢ J) \ (I ×ˢ J)) <
    small m k I * Overlap.mass m n k ((I ×ˢ Ioc 0 k) \ (I ×ˢ J)) := by
  obtain ⟨h₁,h₂⟩ := split_prod hi hj he
  have ha : (m + 1) ^ #I ≤ ∏ i ∈ I, (m + i) := by
    rw [← prod_const]
    exact prod_le_prod fun i h ↦ Nat.add_le_add_left (mem_Ioc.mp (hi h)).1 _
  have hb : ∏ j ∈ J, (n + j) ≤ m ^ #J := by
    rw [← prod_const]
    exact prod_le_prod fun j h ↦ by have := mem_Ioc.mp (hj h); omega
  rw [hc] at hb
  have h := (hb.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self m) hp.ne')).trans_le ha
  rw [h₁,h₂] at h
  exact Nat.lt_of_mul_lt_mul_right h

end Erdos677.MatrixLaw
