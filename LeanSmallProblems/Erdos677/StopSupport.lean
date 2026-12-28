module

public import LeanSmallProblems.Erdos677.SpectrumSingle
public import LeanSmallProblems.Erdos677.ContactDense
public import LeanSmallProblems.Erdos677.EscapeClock

/-!
# 从两段内部删项产生更小反例的障碍

跨越删留边界的格子会留下只出现一次的素数幂。允许逐项除以不同的正整数。
本文件并不假设高处碰撞存在。
-/

@[expose] public section
namespace Erdos677.StopSupport
open Finset SpectrumJoin SpectrumSingle Packets

variable {m n k h x y q : ℕ} {S : Finset ℕ} {f : ℕ → ℕ}

def pool (m n k : ℕ) := block m k ∪ block n k

def dense (m n k h : ℕ) := ∀ z ∈ grid k, h < packet m n k z

def reduce (S : Finset ℕ) (h : ℕ) (f : ℕ → ℕ) :=
  ∀ x ∈ S, ∃ a, 0 < a ∧ a ≤ h ∧ x = a * f x

def witness (f : ℕ → ℕ) (x q : ℕ) := carries (f x) q

lemma unique (hq : k < q) (hx : x ∈ block n k) (hy : y ∈ block n k)
    (h₁ : q ∣ x) (h₂ : q ∣ y) : x = y := by
  have := mem_Icc.mp hx
  have := mem_Icc.mp hy
  rcases lt_trichotomy x y with hl|he|hg
  · have := Nat.le_of_dvd (by omega : 0 < y - x) (Nat.dvd_sub h₂ h₁)
    omega
  · exact he
  have := Nat.le_of_dvd (by omega : 0 < x - y) (Nat.dvd_sub h₁ h₂)
  omega

lemma edge (hd : dense m n k h) (hx : x ∈ block m k) (hy : y ∈ block n k) :
    h < x.gcd y / (x.gcd y).gcd (Nat.lcmUpto k) := by
  have := mem_Icc.mp hx
  have := mem_Icc.mp hy
  have he := hd (x - m, y - n) (mem_product.mpr
    ⟨mem_Ioc.mpr (by omega),mem_Ioc.mpr (by omega)⟩)
  simpa only [packet,cell,Nat.add_sub_of_le (by omega : m ≤ x),
    Nat.add_sub_of_le (by omega : n ≤ y)] using he

lemma remains {a u : ℕ} (ha : 0 < a) (hh : a ≤ h) (heq : x = a * u)
    (he : h < x.gcd y / (x.gcd y).gcd (Nat.lcmUpto k)) :
    ∃ q, k < q ∧ IsPrimePow q ∧ q ∣ u ∧ q ∣ y := by
  have hn : ¬u.gcd y ∣ Nat.lcmUpto k := by
    intro ht
    have hd : x.gcd y ∣ Nat.lcmUpto k * a := by
      have hd : x.gcd y ∣ (a * u).gcd (a*y) :=
        Nat.dvd_gcd (heq ▸ Nat.gcd_dvd_left x y)
          ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ _))
      rw [Nat.gcd_mul_left] at hd
      rw [mul_comm]
      exact hd.trans (Nat.mul_dvd_mul_left _ ht)
    exact he.not_ge ((Nat.le_of_dvd ha ((outside_iff (Nat.lcmUpto_pos _)).mpr hd)).trans hh)
  obtain ⟨q,hq,hd,hnq⟩ := SpectrumBlock.witness hn
  have hgt : k < q := lt_of_not_ge fun h => hnq (Cross.upto hq.pos h)
  obtain ⟨hdx,hdy⟩ := Nat.dvd_gcd_iff.mp hd
  exact ⟨q,hgt,hq,hdx,hdy⟩

lemma crossing (hs : S ⊆ pool m n k) (hf : reduce S h f)
    (hx : x ∈ block m k) (hy : y ∈ block n k) (hi : x ∈ S) (ho : y ∉ S)
    (he : h < x.gcd y / (x.gcd y).gcd (Nat.lcmUpto k)) :
    single (witness f) S := by
  obtain ⟨a,ha,hh,heq⟩ := hf x hi
  obtain ⟨q,hgt,hq,hdx,hdy⟩ := remains ha hh heq he
  refine ⟨q,x,hi,⟨hq,hdx⟩,?_⟩
  rintro z hz ⟨_,hdz⟩
  obtain ⟨b,_,_,hb⟩ := hf z hz
  have hdz' : q ∣ z := hb ▸ (hdz.trans (dvd_mul_left _ b) : q ∣ b * f z)
  rcases mem_union.mp (hs hz) with hz'|hz'
  · exact unique hgt hz' hx hdz' (by rw [heq]; exact hdx.trans (dvd_mul_left _ _))
  exact (ho (unique hgt hz' hy hdz' hdy ▸ hz)).elim

lemma swap (hd : dense m n k h) : dense n m k h := by
  intro z hz
  simpa only [packet,cell,Nat.gcd_comm (m+z.2) (n+z.1)] using
    hd (z.2,z.1) (mem_product.mpr ⟨(mem_product.mp hz).2,(mem_product.mp hz).1⟩)

theorem proper (hk : 0 < k) (hd : dense m n k h) (hs : S ⊂ pool m n k)
    (hne : S.Nonempty) (hf : reduce S h f) : single (witness f) S := by
  by_contra hn
  have forward (x : ℕ) (hx : x ∈ block m k) (hi : x ∈ S) : block n k ⊆ S := by
    intro y hy
    exact by_contra fun ho => hn (crossing hs.1 hf hx hy hi ho (edge hd hx hy))
  have back (y : ℕ) (hy : y ∈ block n k) (hi : y ∈ S) : block m k ⊆ S := by
    intro x hx
    have hs' : S ⊆ pool n m k := by rw [pool,union_comm]; exact hs.1
    exact by_contra fun ho => hn (crossing hs' hf hy hx hi ho (edge (swap hd) hy hx))
  have hm : m + 1 ∈ block m k := mem_Icc.mpr (by omega)
  have ht : n + 1 ∈ block n k := mem_Icc.mpr (by omega)
  obtain ⟨x,hx⟩ := hne
  apply hs.2
  rcases mem_union.mp (hs.1 hx) with h₁|h₂
  · have H := forward x h₁ hx
    exact union_subset (back _ ht (H ht)) H
  have H := back x h₂ hx
  exact union_subset H (forward _ hm (H hm))

theorem high (hk : 0 < k) (h : ℕ) :
    ∃ N, ∀ m n, n + k ≤ m → lcmInterval m k = lcmInterval n k →
      N < m → dense m n k h := by
  obtain ⟨C,hC⟩ := ContactDense.uniform hk
  refine ⟨C * h ^ ContactCover.order k,fun m n hm he ht z hz => ?_⟩
  by_contra! hl
  exact ht.not_ge ((hC m n hm he z hz).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)))

lemma hit {T : Finset ℕ} (hf : ∀ z ∈ T, 0 < f z) (hq : IsPrimePow q)
    (hd : q ∣ T.lcm f) : ∃ z ∈ T, q ∣ f z := by
  obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff _).mp hq
  rw [← RepeatBase.level_one,RepeatBase.level_iff T f hf hp he one_pos] at hd
  obtain ⟨z,hz⟩ := card_pos.mp hd
  exact ⟨z,mem_filter.mp hz⟩

/-- 两个子集允许混合来自左右两段的项，甚至不需要等长或连续。 -/
theorem no_child {A B : Finset ℕ} (hk : 0 < k) (hd : dense m n k h)
    (hs : A ∪ B ⊂ pool m n k) (hne : (A ∪ B).Nonempty) (hab : Disjoint A B)
    (hf : reduce (A ∪ B) h f) : A.lcm f ≠ B.lcm f := by
  have hpos (z) (hz : z ∈ A ∪ B) : 0 < f z := by
    obtain ⟨a,_,_,ha⟩ := hf z hz
    apply Nat.pos_of_mul_pos_left (a := a)
    rw [← ha]
    have h := hs.1 hz
    simp only [pool,block,mem_union,mem_Icc] at h
    omega
  obtain ⟨q,x,hx,⟨hq,hq'⟩,hu⟩ := proper hk hd hs hne hf
  intro he
  rcases mem_union.mp hx with ha|hb
  · have hdq : q ∣ B.lcm f := he ▸ hq'.trans (dvd_lcm (f := f) ha)
    obtain ⟨y,hy,hs'⟩ := hit (fun z hz => hpos z (mem_union_right _ hz)) hq hdq
    exact disjoint_left.mp hab ha ((hu y (mem_union_right _ hy) ⟨hq,hs'⟩) ▸ hy)
  have hdq : q ∣ A.lcm f := he ▸ hq'.trans (dvd_lcm (f := f) hb)
  obtain ⟨y,hy,hs'⟩ := hit (fun z hz => hpos z (mem_union_left _ hz)) hq hdq
  exact disjoint_left.mp hab ((hu y (mem_union_left _ hy) ⟨hq,hs'⟩) ▸ hy) hb

open EscapeClock

/-- 在稠密表上，第一步已经到达长度 k 或越过它。 -/
theorem jump (hk : 0 < k) (hd : dense m n k 1) : k ≤ advance m n 1 := by
  have h := edge hd (show m + 1 ∈ block m k from mem_Icc.mpr (by omega))
    (show n + k ∈ block n k from mem_Icc.mpr (by omega))
  have hn : ¬(m+1).gcd (n+k) ∣ Nat.lcmUpto k := by
    intro ht
    have hu := (outside_iff (b := 1) (Nat.lcmUpto_pos k)).mpr (by simpa using ht)
    exact h.ne' (Nat.dvd_one.mp hu)
  obtain ⟨q,hq,ha,hb⟩ := SpectrumBlock.witness hn
  obtain ⟨h₁,h₂⟩ := Nat.dvd_gcd_iff.mp ha
  have hqk : k < q := lt_of_not_ge fun hl => hb (Cross.upto hq.pos hl)
  have htop := first_le (show n < n + k by omega) h₂
  have hlo := first_pos n hq.pos
  have he := unique hqk (show n + first n q ∈ block n k from mem_Icc.mpr (by omega))
    (show n + k ∈ block n k from mem_Icc.mpr (by omega)) (first_hit _ hq.pos) h₂
  have hw : q ∣ lcmInterval m 1 := h₁.trans (dvd_lcmInterval (by omega) le_rfl)
  have hle := (arrival hq).mpr (hw.trans (advance_le.mp
    (show advance m n 1 ≤ advance m n 1 from le_rfl)).2.1)
  omega

theorem dichotomy (hk : 0 < k) (hd : dense m n k 1) :
    (lcmInterval m k = lcmInterval n k ∧ ∀ t, 0 < t → t ≤ k → advance m n t = k) ∨
    (lcmInterval m k ≠ lcmInterval n k ∧ k < advance m n (advance m n 1)) := by
  have h := jump hk hd
  by_cases he : lcmInterval m k = lcmInterval n k
  · exact Or.inl ⟨he,fun t ht hl => le_antisymm ((mono m n hl).trans_eq (fixed.mpr he))
      (h.trans (mono m n ht))⟩
  exact Or.inr ⟨he, ((extensive m n k).lt_of_ne fun e =>
    he (fixed.mp e.symm)).trans_le (mono m n h)⟩

end Erdos677.StopSupport
