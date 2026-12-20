module

public import LeanSmallProblems.Erdos677.Distribution

/-!
# Erdős 677 矩形容量、全部列与最小反例的割条件
-/

@[expose] public section
namespace Erdos677.MatrixLaw
open Finset Packets Overlap Readout

def block (a : ℕ) (I : Finset ℕ) := I.lcm fun i ↦ a + i

variable {m n k : ℕ} {I J : Finset ℕ}

theorem interval (a r t : ℕ) : block a (Ioc r (r + t)) = lcmInterval (a + r) t := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i hi
    have := mem_Ioc.mp hi
    exact dvd_lcmInterval (by omega) (by omega)
  · apply Finset.lcm_dvd
    intro y hy
    have := mem_Ioc.mp hy
    have hi : y - a ∈ Ioc r (r + t) := mem_Ioc.mpr (by omega)
    simpa [block,Nat.add_sub_of_le (by omega : a ≤ y)] using
      (dvd_lcm (f := fun i ↦ a + i) hi)

lemma full (a k : ℕ) : block a (Ioc 0 k) = lcmInterval a k := by
  simpa using interval a 0 k

lemma block_dvd (a : ℕ) (h : I ⊆ Ioc 0 k) : block a I ∣ lcmInterval a k := by
  rw [← full]
  exact Finset.lcm_dvd fun _ hi ↦ dvd_lcm (h hi)

private lemma place {p e : ℕ} (hp : p.Prime) (he : e ≠ 0)
    (hi : I ⊆ Ioc 0 k) (hd : p ^ e ∣ block m I) :
    ∃ i ∈ I, p ^ e ∣ m + i := by
  have hh (i : ℕ) (h : i ∈ I) : m + i ≠ 0 := by have := mem_Ioc.mp (hi h); omega
  unfold block at hd
  rw [hp.pow_dvd_iff_le_factorization (lcm_ne_zero_iff.mpr hh), Finset.factorization_lcm hh,
    Finset.le_sup_iff (by simpa using Nat.pos_of_ne_zero he)] at hd
  obtain ⟨i,h,h'⟩ := hd
  exact ⟨i,h,(hp.pow_dvd_iff_le_factorization (hh i h)).mpr h'⟩

/-- 任意矩形，包括空行集或空列集。 -/
theorem rectangle (m n : ℕ) (hi : I ⊆ Ioc 0 k) (hj : J ⊆ Ioc 0 k) :
    (I ×ˢ J).lcm (cell m n) = (block m I).gcd (block n J) := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro z hz
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (dvd_lcm hu))
      ((Nat.gcd_dvd_right _ _).trans (dvd_lcm hv))
  · rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp hd
    by_cases he : e = 0
    · simp [he]
    obtain ⟨hu,hv⟩ := Nat.dvd_gcd_iff.mp hd
    obtain ⟨i,ha,hx⟩ := place hp he hi hu
    obtain ⟨j,hb,hy⟩ := place hp he hj hv
    exact dvd_trans (Nat.dvd_gcd hx hy) (dvd_lcm (f := cell m n)
      (show (i,j) ∈ I ×ˢ J from mem_product.mpr ⟨ha,hb⟩))

theorem mass_rect (m n : ℕ) (hi : I ⊆ Ioc 0 k) (hj : J ⊆ Ioc 0 k) :
    mass m n k (I ×ˢ J) = outside ((block m I).gcd (block n J)) k := by
  rw [← rectangle m n hi hj]
  exact exact_product le_rfl (product_subset_product hi hj)
    (fun _ hz ↦ dvd_lcm hz) (fun _ h ↦ Finset.lcm_dvd h)

/-- 保留小素数幂层后，任意选行与选列的最小公倍数都精确分解为内部项和越界项。 -/
theorem decompose (hi : I ⊆ Ioc 0 k) (hj : J ⊆ Ioc 0 k)
    (he : lcmInterval m k = lcmInterval n k) :
    block m I = (block m I).gcd (Nat.lcmUpto k) *
      (mass m n k ((I ×ˢ Ioc 0 k) \ (I ×ˢ J)) * mass m n k (I ×ˢ J)) ∧
    block n J = (block n J).gcd (Nat.lcmUpto k) *
      (mass m n k ((Ioc 0 k ×ˢ J) \ (I ×ˢ J)) * mass m n k (I ×ˢ J)) := by
  have h₁ := prod_sdiff (f := packet m n k) (product_subset_product (Subset.refl I) hj)
  have h₂ := prod_sdiff (f := packet m n k) (product_subset_product hi (Subset.refl J))
  unfold Overlap.mass
  rw [h₁,h₂]
  have hx := mass_rect m n hi (Subset.refl (Ioc 0 k))
  have hy := mass_rect m n (Subset.refl (Ioc 0 k)) hj
  rw [full,← he,Nat.gcd_eq_left (block_dvd m hi)] at hx
  rw [full,he,Nat.gcd_eq_right (block_dvd n hj)] at hy
  unfold Overlap.mass outside at hx hy
  rw [hx,hy,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  exact ⟨rfl,rfl⟩

theorem cut_iff (hi : I ⊆ Ioc 0 k) (hj : J ⊆ Ioc 0 k)
    (he : lcmInterval m k = lcmInterval n k) :
    block m I = block n J ↔
      (block m I).gcd (Nat.lcmUpto k) = (block n J).gcd (Nat.lcmUpto k) ∧
      mass m n k ((I ×ˢ Ioc 0 k) \ (I ×ˢ J)) = 1 ∧
      mass m n k ((Ioc 0 k ×ˢ J) \ (I ×ˢ J)) = 1 := by
  obtain ⟨hx,hy⟩ := decompose hi hj he
  constructor
  · intro h
    have hp := Nat.pos_of_dvd_of_pos (block_dvd m hi) (lcmInterval_pos m k)
    rw [mass_rect m n hi hj,← h,Nat.gcd_self] at hx hy
    have key (c : ℕ) (hc : block m I = (block m I).gcd (Nat.lcmUpto k) *
        (c * outside (block m I) k)) : c = 1 := by
      unfold outside at hc
      rw [mul_left_comm,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at hc
      exact Nat.eq_of_mul_eq_mul_right hp (hc.symm.trans (one_mul _).symm)
    exact ⟨by rw [h],key _ hx,key _ hy⟩
  · rintro ⟨hl,ha,hb⟩
    rw [ha,hl] at hx
    rw [hb] at hy
    exact hx.trans hy.symm

def collision (k : ℕ) : Prop :=
  0 < k ∧ ∃ m n, n + k ≤ m ∧ lcmInterval m k = lcmInterval n k

theorem least (h : ¬ StatementFC) :
    ∃ k, collision k ∧ ∀ t < k, ¬ collision t := by
  classical
  unfold StatementFC at h
  push Not at h
  obtain ⟨m,n,k,hk,hm,he⟩ := h
  have hw : ∃ l, collision l := ⟨k,hk,m,n,hm,he⟩
  exact ⟨Nat.find hw,Nat.find_spec hw,fun _ ht ↦ Nat.find_min hw ht⟩

/-- 最小反例的每对子窗口必须被小素数幂或至少一个越界因子区分。 -/
theorem minimal_cut {a b t : ℕ} (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k) (hmin : ∀ l < k, ¬ collision l)
    (ht : 0 < t) (htk : t < k) (ha : a + t ≤ k) (hb : b + t ≤ k)
    (hs : (lcmInterval (m + a) t).gcd (Nat.lcmUpto k) =
      (lcmInterval (n + b) t).gcd (Nat.lcmUpto k)) :
    let R := Ioc a (a + t)
    let S := Ioc b (b + t)
    mass m n k ((R ×ˢ Ioc 0 k) \ (R ×ˢ S)) ≠ 1 ∨
      mass m n k ((Ioc 0 k ×ˢ S) \ (R ×ˢ S)) ≠ 1 := by
  dsimp only
  have h₁ : Ioc a (a + t) ⊆ Ioc 0 k := Ioc_subset_Ioc (by omega) ha
  have h₂ : Ioc b (b + t) ⊆ Ioc 0 k := Ioc_subset_Ioc (by omega) hb
  rw [← interval,← interval] at hs
  by_contra! h
  have eq := (cut_iff h₁ h₂ he).mpr ⟨hs,h⟩
  rw [interval,interval] at eq
  exact hmin t htk ⟨ht,m + a,n + b,by omega,eq⟩

end Erdos677.MatrixLaw
