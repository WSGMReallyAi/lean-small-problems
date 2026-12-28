module

public import LeanSmallProblems.Erdos677.EscapeSpectrum

/-!
# 正整数闭区间的端点与素数幂

用闭区间处理端点的加入和删去。空区间的最小公倍数为 1。
-/

@[expose] public section
namespace Erdos677.SpectrumBlock
open Finset

variable {a b c d t q g : ℕ}

def mass (a b : ℕ) := (Icc a b).lcm id

theorem convert (m k : ℕ) : mass (m + 1) (m + k) = lcmInterval m k := by
  unfold mass lcmInterval
  rw [show Icc (m + 1) (m + k) = Ioc m (m + k) by ext; simp]

theorem portion (ha : 0 < a) (hab : a ≤ b) :
    mass a b = lcmInterval (a - 1) (b + 1 - a) := by
  rw [← convert,show a - 1 + 1 = a by omega,show a - 1 + (b + 1 - a) = b by omega]

theorem positive (ha : 0 < a) (b : ℕ) : 0 < mass a b := by
  rcases le_or_gt a b with h|h
  · rw [portion ha h]
    exact lcmInterval_pos _ _
  · simp [mass,Icc_eq_empty_of_lt h]

theorem entry (hl : a ≤ t) (hr : t ≤ b) : t ∣ mass a b :=
  Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hl,hr⟩)

theorem all_dvd : mass a b ∣ g ↔ ∀ t, a ≤ t → t ≤ b → t ∣ g := by
  refine ⟨fun h _ hl hr => (entry hl hr).trans h,fun h => ?_⟩
  exact Finset.lcm_dvd fun t ht => h t (mem_Icc.mp ht).1 (mem_Icc.mp ht).2

theorem part (hl : a ≤ c) (hr : d ≤ b) : mass c d ∣ mass a b :=
  all_dvd.mpr fun _ h₁ h₂ => entry (hl.trans h₁) (h₂.trans hr)

theorem inside (h : mass a b = mass c d)
    (hs : a ≤ t) (ht : t ≤ c) (hu : d ≤ g) (hv : g ≤ b) :
    mass t g = mass a b :=
  Nat.dvd_antisymm (part hs hv) (h.symm ▸ part ht hu : mass a b ∣ mass t g)

theorem hit (ha : 0 < a) (hq : IsPrimePow q) :
    q ∣ mass a b ↔ ∃ t, a ≤ t ∧ t ≤ b ∧ q ∣ t := by
  refine ⟨fun h => ?_,fun ⟨_,hl,hr,hd⟩ => hd.trans (entry hl hr)⟩
  rcases le_or_gt a b with he|he
  · rw [portion ha he] at h
    obtain ⟨p,e,hp,h₁,rfl⟩ := (isPrimePow_nat_iff _).mp hq
    obtain ⟨z,hz,hd⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp h₁ h
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hz
    exact ⟨z,by omega,by omega,hd⟩
  · have hn := hq.one_lt
    simp [mass,Icc_eq_empty_of_lt he] at h
    omega

theorem witness (h : ¬g ∣ t) : ∃ q, IsPrimePow q ∧ q ∣ g ∧ ¬q ∣ t := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at h
  push Not at h
  obtain ⟨p,e,hp,hg,ht⟩ := h
  have he : 0 < e := Nat.pos_of_ne_zero fun hh => ht (by simp [hh])
  exact ⟨_,(isPrimePow_nat_iff _).mpr ⟨p,e,hp,he,rfl⟩,hg,ht⟩

theorem combine (hab : a < b) :
    Nat.lcm (mass a (b - 1)) (mass (a + 1) b) = mass a b := by
  refine Nat.lcm_eq_iff.mpr ⟨part le_rfl (by omega),part (by omega) le_rfl,?_⟩
  intro z hl hr
  apply all_dvd.mpr
  intro t ht hu
  by_cases h : t = a
  · exact all_dvd.mp hl _ ht (by omega)
  · exact all_dvd.mp hr _ (by omega) hu

end Erdos677.SpectrumBlock
