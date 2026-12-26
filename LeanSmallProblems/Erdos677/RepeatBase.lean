module

public import LeanSmallProblems.Erdos677.SlopeProbe

/-!
# 任意有限正整数族的重复层

取所有不同指标的两两最大公因数的最小公倍数。它是让余因子两两互素所需的
最小公共约除量，并给出原乘积到最小公倍数的精确损耗。
-/

@[expose] public section
namespace Erdos677.RepeatBase
open Finset

section Base

variable {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ)

def R : ℕ := S.lcm fun i ↦ (S.erase i).lcm fun j ↦ (f i).gcd (f j)

theorem R_dvd_iff {Q : ℕ} :
    R S f ∣ Q ↔ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (f i).gcd (f j) ∣ Q := by
  simp only [R, Finset.lcm_dvd_iff, mem_erase]
  exact ⟨fun h i hi j hj he ↦ h i hi j ⟨he.symm,hj⟩,
    fun h i hi j hj ↦ h i hi j hj.2 hj.1.symm⟩

theorem R_dvd : R S f ∣ S.lcm f :=
  (R_dvd_iff S f).mpr fun _ hi _ _ _ ↦ (Nat.gcd_dvd_left _ _).trans (dvd_lcm hi)

variable (hf : ∀ i ∈ S, 0 < f i)
include hf

theorem R_pos : 0 < R S f :=
  Nat.pos_of_dvd_of_pos (R_dvd S f)
    (Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i hi ↦ (hf i hi).ne'))

omit [DecidableEq ι] in
private lemma locate {p e : ℕ} (hp : p.Prime) (he : 0 < e) (hd : p ^ e ∣ S.lcm f) :
    ∃ i ∈ S, p ^ e ∣ f i := by
  have hn := fun i hi ↦ (hf i hi).ne'
  rw [hp.pow_dvd_iff_le_factorization (lcm_ne_zero_iff.mpr hn), Finset.factorization_lcm hn,
    Finset.le_sup_iff (by simpa using he)] at hd
  obtain ⟨i,hi,h⟩ := hd
  exact ⟨i,hi,(hp.pow_dvd_iff_le_factorization (hn i hi)).mpr h⟩

/-- 素数幂计入重复层当且仅当至少有两个不同指标承载它。 -/
theorem R_iff {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    p ^ e ∣ R S f ↔ ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ p ^ e ∣ f i ∧ p ^ e ∣ f j := by
  constructor
  · intro hd
    have hn (i) (hi : i ∈ S) : 0 < ((S.erase i).lcm fun j ↦ (f i).gcd (f j)) :=
      Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun _ _ ↦ (Nat.gcd_pos_of_pos_left _ (hf i hi)).ne')
    obtain ⟨i,hi,hu⟩ := locate S _ hn hp he hd
    obtain ⟨j,hj,h⟩ := locate (S.erase i) (fun j ↦ (f i).gcd (f j))
      (fun _ _ ↦ Nat.gcd_pos_of_pos_left _ (hf i hi)) hp he hu
    exact ⟨i,hi,j,(mem_erase.mp hj).2,(mem_erase.mp hj).1.symm,Nat.dvd_gcd_iff.mp h⟩
  · rintro ⟨i,hi,j,hj,hne,h₁,h₂⟩
    exact (Nat.dvd_gcd h₁ h₂).trans ((R_dvd_iff S f).mp dvd_rfl i hi j hj hne)

theorem optimal {Q : ℕ} (hq : 0 < Q) :
    R S f ∣ Q ↔ ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (f i / (f i).gcd Q).Coprime (f j / (f j).gcd Q) := by
  rw [R_dvd_iff]
  constructor
  · intro h i hi j hj hne
    have hd := h i hi j hj hne
    exact Nat.Coprime.of_dvd
      (Nat.div_dvd_div_left (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hd))
      (Nat.div_dvd_div_left (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd (Nat.gcd_dvd_right _ _) hd))
      (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (hf i hi)))
  · intro h i hi j hj hne
    have hd := Nat.dvd_gcd
      ((Nat.gcd_dvd_left (f i) (f j)).trans ((Packets.outside_iff hq).mp dvd_rfl))
      ((Nat.gcd_dvd_right (f i) (f j)).trans ((Packets.outside_iff hq).mp dvd_rfl))
    rwa [Nat.gcd_mul_left,(h i hi j hj hne).gcd_eq_one,mul_one] at hd

/-- 任取吸收全部重复层的正整数，不要求它整除原最小公倍数。 -/
theorem split_above {Q : ℕ} (hq : 0 < Q) (hd : R S f ∣ Q) :
    S.lcm f = (S.lcm f).gcd Q * ∏ i ∈ S, f i / (f i).gcd Q := by
  have he : (∏ i ∈ S, f i / (f i).gcd Q) = S.lcm f / (S.lcm f).gcd Q := by
    apply Nat.dvd_antisymm
    · apply prod_dvd_of_isRelPrime (fun i hi j hj hne ↦ Nat.coprime_iff_isRelPrime.mp
        ((optimal S f hf hq).mp hd i hi j hj hne))
      intro i hi
      exact (Packets.outside_iff hq).mpr ((dvd_lcm (f := f) hi).trans
        ((Packets.outside_iff hq).mp dvd_rfl))
    · apply (Packets.outside_iff hq).mpr
      apply Finset.lcm_dvd
      intro i hi
      exact (Packets.outside_iff hq).mp (dvd_prod_of_mem (fun j ↦ f j / (f j).gcd Q) hi)
  rw [he,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

theorem split :
    S.lcm f = R S f * ∏ i ∈ S, f i / (f i).gcd (R S f) := by
  simpa only [Nat.gcd_eq_right (R_dvd S f)] using
    split_above S f hf (R_pos S f hf) dvd_rfl

omit hf in
theorem R_dvd_prod_gcd : R S f ∣ ∏ i ∈ S, (f i).gcd (R S f) := by
  apply (R_dvd_iff S f).mpr
  intro i hi j hj hne
  have hd := (R_dvd_iff S f).mp dvd_rfl i hi j hj hne
  exact (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hd).trans
    (dvd_prod_of_mem (fun u ↦ (f u).gcd (R S f)) hi)

/-- 从乘积换到最小公倍数的损耗，只涉及各项的重复部分。 -/
theorem loss :
    S.lcm f * ((∏ i ∈ S, (f i).gcd (R S f)) / R S f) = ∏ i ∈ S, f i := by
  rw [split S f hf, mul_right_comm, Nat.mul_div_cancel' (R_dvd_prod_gcd S f), ← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

end Base

section Hierarchy

variable {ι : Type*} (S : Finset ι) (f : ι → ℕ)

/-- 第 r 层收集至少出现 r 次的素数幂。只使用 r ≥ 1 的层。 -/
def level (r : ℕ) : ℕ := (S.powersetCard r).lcm fun T ↦ T.gcd f

theorem level_dvd {r : ℕ} (hr : 0 < r) : level S f r ∣ S.lcm f := by
  apply Finset.lcm_dvd
  intro T hT
  obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hT
  obtain ⟨i,hi⟩ := card_pos.mp (h₂.symm ▸ hr : 0 < #T)
  exact (Finset.gcd_dvd hi).trans (dvd_lcm (h₁ hi))

theorem level_one : level S f 1 = S.lcm f := by
  apply Nat.dvd_antisymm (level_dvd S f one_pos)
  apply Finset.lcm_dvd
  intro i hi
  have h : ({i} : Finset ι) ∈ S.powersetCard 1 :=
    mem_powersetCard.mpr ⟨singleton_subset_iff.mpr hi,card_singleton _⟩
  simpa only [level,Finset.gcd_singleton,normalize_eq] using
    (dvd_lcm (f := fun T : Finset ι ↦ T.gcd f) h)

variable (hf : ∀ i ∈ S, 0 < f i)
include hf

theorem level_pos {r : ℕ} (hr : 0 < r) : 0 < level S f r :=
  Nat.pos_of_dvd_of_pos (level_dvd S f hr)
    (Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i hi ↦ (hf i hi).ne'))

theorem level_iff {p e r : ℕ} (hp : p.Prime) (he : 0 < e) (hr : 0 < r) :
    p ^ e ∣ level S f r ↔ r ≤ #{i ∈ S | p ^ e ∣ f i} := by
  constructor
  · intro hd
    have hg (T : Finset ι) (hT : T ∈ S.powersetCard r) : 0 < T.gcd f := by
      obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hT
      obtain ⟨i,hi⟩ := card_pos.mp (h₂.symm ▸ hr : 0 < #T)
      exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd hi) (hf i (h₁ hi))
    obtain ⟨T,hT,h⟩ := locate _ _ hg hp he hd
    obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hT
    exact h₂.ge.trans (card_le_card (fun _ hi ↦
      mem_filter.mpr ⟨h₁ hi,h.trans (Finset.gcd_dvd hi)⟩))
  · intro h
    obtain ⟨T,hT,hc⟩ := exists_subset_card_eq h
    have hg : p ^ e ∣ T.gcd f := Finset.dvd_gcd fun _ hi ↦ (mem_filter.mp (hT hi)).2
    exact hg.trans (dvd_lcm (f := fun U : Finset ι ↦ U.gcd f)
      (mem_powersetCard.mpr ⟨fun _ hi ↦ (mem_filter.mp (hT hi)).1,hc⟩))

theorem level_two [DecidableEq ι] : level S f 2 = R S f := by
  have he (p e : ℕ) (hp : p.Prime) : p ^ e ∣ level S f 2 ↔ p ^ e ∣ R S f := by
    by_cases h : e = 0
    · simp [h]
    have h' := Nat.pos_of_ne_zero h
    rw [level_iff S f hf hp h' (by decide), R_iff S f hf hp h']
    change 1 < _ ↔ _
    simp only [one_lt_card,mem_filter]
    aesop
  exact Nat.dvd_antisymm
    ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p e hp ↦ (he p e hp).mp)
    ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p e hp ↦ (he p e hp).mpr)

omit hf in
private lemma tally {a b : ℕ} (h : a ≤ b) :
    (∑ i ∈ Ioc 0 b, if i ≤ a then 1 else 0 : ℕ) = a := by
  rw [sum_boole,show {i ∈ Ioc 0 b | i ≤ a} = Ioc 0 a by
    ext i; simp only [mem_filter,mem_Ioc]; omega,Nat.card_Ioc]
  simp

omit hf in
private lemma count {p U : ℕ} (hp : p.Prime) (hu : 0 < U)
    (hg : ∀ i ∈ S, 0 < f i) (hd : ∀ i ∈ S, f i ∣ U) :
    (∏ i ∈ S, f i).factorization p =
      ∑ e ∈ Ioc 0 (U.factorization p), #{i ∈ S | p ^ e ∣ f i} := by
  rw [Nat.factorization_prod_apply (fun i hi ↦ (hg i hi).ne')]
  have hb (e : ℕ) : #{i ∈ S | p ^ e ∣ f i} =
      ∑ i ∈ S, (if p ^ e ∣ f i then 1 else 0 : ℕ) := by simp
  simp_rw [hb]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  simp_rw [hp.pow_dvd_iff_le_factorization (hg i hi).ne']
  exact (tally ((Nat.factorization_le_iff_dvd (hg i hi).ne' hu.ne').mpr (hd i hi) p)).symm

/-- 全部重数层的乘积等于原乘积。允许空族、重复值和任意重数。 -/
theorem product :
    (∏ r ∈ Ioc 0 #S, level S f r) = ∏ i ∈ S, f i := by
  have hg (r) (hr : r ∈ Ioc 0 #S) := level_pos S f hf (mem_Ioc.mp hr).1
  have hu : 0 < S.lcm f :=
    Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i hi ↦ (hf i hi).ne')
  apply Nat.eq_of_factorization_eq (prod_pos hg).ne' (prod_pos hf).ne'
  intro p
  by_cases hp : p.Prime
  · rw [count _ _ hp hu hg (fun _ hr ↦ level_dvd S f (mem_Ioc.mp hr).1),
      count _ _ hp hu hf (fun _ hi ↦ dvd_lcm hi)]
    apply sum_congr rfl
    intro e he
    have h : {r ∈ Ioc 0 #S | p ^ e ∣ level S f r} =
        Ioc 0 #{i ∈ S | p ^ e ∣ f i} := by
      ext r
      rw [mem_filter,mem_Ioc,mem_Ioc]
      by_cases hr : 0 < r
      · rw [level_iff S f hf hp (mem_Ioc.mp he).1 hr]
        have := card_filter_le S (fun i ↦ p ^ e ∣ f i)
        omega
      simp [hr]
    rw [h,Nat.card_Ioc,Nat.sub_zero]
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp,Nat.factorization_eq_zero_of_not_prime _ hp]

/-- 除第一层以外的全部重数层相乘，恰为从乘积换到最小公倍数的损耗。 -/
theorem lcm_loss :
    S.lcm f * (∏ r ∈ Ioc 1 #S, level S f r) = ∏ i ∈ S, f i := by
  by_cases hs : S = ∅
  · simp [hs]
  have hp := card_pos.mpr (ne_empty_iff_nonempty.mp hs)
  have hu : Ioc 0 #S = insert 1 (Ioc 1 #S) := by
    ext r
    simp only [mem_Ioc,mem_insert]
    omega
  rw [← product S f hf,hu,prod_insert (by simp),level_one]

theorem level_antitone {r t : ℕ} (hr : 0 < r) (ht : r ≤ t) :
    level S f t ∣ level S f r := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  by_cases he : e = 0
  · simp [he]
  have he' := Nat.pos_of_ne_zero he
  exact (level_iff S f hf hp he' hr).mpr
    (ht.trans ((level_iff S f hf hp he' (hr.trans_le ht)).mp hd))

/-- 只要每个指定的素数幂至少出现 t 次，就能从乘积中扣除 t-1 层。
不同素数幂允许由不同的指标集承载。 -/
theorem save_at {q t : ℕ} (ht : 0 < t)
    (hw : ∀ p e : ℕ, p.Prime → 0 < e → p ^ e ∣ q → t ≤ #{i ∈ S | p ^ e ∣ f i}) :
    S.lcm f * q ^ (t - 1) ∣ ∏ i ∈ S, f i := by
  have hd : q ∣ level S f t := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp h
    rcases Nat.eq_zero_or_pos e with he | he
    · simp [he]
    exact (level_iff S f hf hp he ht).mpr (hw p e hp he h)
  rw [← lcm_loss S f hf]
  apply Nat.mul_dvd_mul_left
  by_cases hs : t ≤ #S
  · have hsub : Ioc 1 t ⊆ Ioc 1 #S := fun _ hi ↦
      mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2.trans hs⟩
    rw [← Nat.card_Ioc, ← prod_const]
    apply dvd_trans _ (prod_dvd_prod_of_subset _ _ _ hsub)
    exact prod_dvd_prod_of_dvd _ _ fun _ hi ↦ hd.trans
      (level_antitone S f hf (by have := (mem_Ioc.mp hi).1; omega) (mem_Ioc.mp hi).2)
  · have h : S.powersetCard t = ∅ := by
      ext T
      simp only [mem_powersetCard, notMem_empty, iff_false]
      exact fun h ↦ hs (h.2 ▸ card_le_card h.1)
    have hq : q = 1 := Nat.eq_one_of_dvd_one (by simpa [level,h] using hd)
    simp [hq]

end Hierarchy
end Erdos677.RepeatBase
