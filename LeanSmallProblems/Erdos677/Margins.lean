module

public import LeanSmallProblems.Erdos677.Profile

/-!
# Erdős 677 两侧最小公倍数不等时的割

保留每个成员中未进入对侧最小公倍数的部分。所有等势割同时严格等价于
截断后的两组成员严格分离。
-/

@[expose] public section
namespace Erdos677.MatrixLaw
open Finset Packets

def cap (a b k i : ℕ) := (a + i).gcd (lcmInterval b k)

def missing (a b k : ℕ) (I : Finset ℕ) := ∏ i ∈ I, ((a + i) / cap a b k i)

def out (m n k : ℕ) (I J : Finset ℕ) :=
  Overlap.mass m n k ((I ×ˢ Ioc 0 k) \ (I ×ˢ J))

def back (m n k : ℕ) (I J : Finset ℕ) :=
  Overlap.mass m n k ((Ioc 0 k ×ˢ J) \ (I ×ˢ J))

variable {m n k : ℕ} {I J : Finset ℕ}

lemma cap_factor (a b k i : ℕ) :
    cap a b k i = (a+i).gcd (Nat.lcmUpto k) * Readout.outside (cap a b k i) k := by
  have h : (cap a b k i).gcd (Nat.lcmUpto k) = (a+i).gcd (Nat.lcmUpto k) := by
    rw [cap,Nat.gcd_assoc,Nat.gcd_eq_right (Signal.base_dvd b k)]
  rw [← h,Readout.outside,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

theorem capped (m n : ℕ) (hi : I ⊆ Ioc 0 k) (hj : J ⊆ Ioc 0 k) :
    (∏ i ∈ I, cap m n k i) = small m k I * out m n k I J * Overlap.mass m n k (I ×ˢ J) ∧
    (∏ j ∈ J, cap n m k j) = small n k J * back m n k I J * Overlap.mass m n k (I ×ˢ J) := by
  unfold small out back Overlap.mass
  rw [mul_assoc,mul_assoc,prod_sdiff (product_subset_product (Subset.refl I) hj),
    prod_sdiff (product_subset_product hi (Subset.refl J))]
  constructor
  · rw [prod_product,← prod_mul_distrib]
    refine prod_congr rfl fun i hit ↦ ?_
    have e := mass_rect m n (singleton_subset_iff.mpr (hi hit)) (Subset.refl (Ioc 0 k))
    rw [full] at e
    rw [cap_factor]
    congr 1
    simpa [block,Overlap.mass,prod_product,cap] using e.symm
  · rw [prod_product,prod_comm (s := Ioc 0 k),← prod_mul_distrib]
    refine prod_congr rfl fun j hjt ↦ ?_
    have e := mass_rect m n (Subset.refl (Ioc 0 k)) (singleton_subset_iff.mpr (hj hjt))
    rw [full,Nat.gcd_comm] at e
    rw [cap_factor]
    congr 1
    simpa [block,Overlap.mass,prod_product,cap] using e.symm

lemma inside_pos (m n : ℕ) (hi : I ⊆ Ioc 0 k) (hj : J ⊆ Ioc 0 k) :
    0 < Overlap.mass m n k (I ×ˢ J) :=
  prod_pos fun _ hz ↦ packet_pos m n k (product_subset_product hi hj hz)

/-- 两个任意整数权可比较任意有理比值。 -/
theorem ratio (m n u v : ℕ) (hi : I ⊆ Ioc 0 k) (hj : J ⊆ Ioc 0 k) :
    u * (small n k J * back m n k I J) < v * (small m k I * out m n k I J) ↔
      u * (∏ j ∈ J, cap n m k j) < v * (∏ i ∈ I, cap m n k i) := by
  obtain ⟨hx,hy⟩ := capped m n hi hj
  rw [hx,hy,← mul_assoc u (_ * _) _,← mul_assoc v (_ * _) _,
    mul_lt_mul_iff_left₀ (inside_pos m n hi hj)]

theorem all_cuts (m n k : ℕ) :
    (∀ I ⊆ Ioc 0 k, ∀ J ⊆ Ioc 0 k, #J = #I → 0 < #I →
      small n k J * back m n k I J < small m k I * out m n k I J) ↔
    ∀ i ∈ Ioc 0 k, ∀ j ∈ Ioc 0 k, cap n m k j < cap m n k i := by
  constructor
  · intro h i hi j hj
    have ha := singleton_subset_iff.mpr hi
    have hb := singleton_subset_iff.mpr hj
    have hh := (ratio m n 1 1 ha hb).mp (by simpa using h _ ha _ hb (by simp) (by simp))
    simpa using hh
  · intro h I hi J hj hc hp
    have hp' : 0 < #J := hc.symm ▸ hp
    obtain ⟨j,hj',hm⟩ := exists_max_image J (cap n m k) (card_pos.mp hp')
    have hu : (∏ l ∈ J, cap n m k l) ≤ cap n m k j ^ #J := by
      rw [← prod_const]
      exact prod_le_prod hm
    have hl : (cap n m k j + 1) ^ #I ≤ ∏ i ∈ I, cap m n k i := by
      rw [← prod_const]
      exact prod_le_prod fun i hit ↦ h i (hi hit) j (hj hj')
    rw [hc] at hu
    have ht := (hu.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) hp.ne')).trans_le hl
    simpa using (ratio m n 1 1 hi hj).mpr (by simpa using ht)

theorem recover_prod (a b k : ℕ) (I : Finset ℕ) :
    missing a b k I * (∏ i ∈ I, cap a b k i) = ∏ i ∈ I, (a+i) := by
  rw [missing,← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

theorem corrected (hi : I ⊆ Ioc 0 k) (hj : J ⊆ Ioc 0 k)
    (hm : n + k ≤ m) (hc : #J = #I) (hp : 0 < #I) :
    missing n m k J * (small n k J * back m n k I J) <
      missing m n k I * (small m k I * out m n k I J) := by
  rw [ratio m n _ _ hi hj,recover_prod,recover_prod]
  have ha : (m + 1) ^ #I ≤ ∏ i ∈ I, (m + i) := by
    rw [← prod_const]
    exact prod_le_prod fun i h ↦ Nat.add_le_add_left (mem_Ioc.mp (hi h)).1 _
  have hb : ∏ j ∈ J, (n + j) ≤ m ^ #J := by
    rw [← prod_const]
    exact prod_le_prod fun j h ↦ by have := mem_Ioc.mp (hj h); omega
  rw [hc] at hb
  exact (hb.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self m) hp.ne')).trans_le ha

end Erdos677.MatrixLaw
