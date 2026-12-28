module

public import LeanSmallProblems.Erdos677.SpectrumFamily

/-!
# 包含极小区间与端点冲突的连接

两个相交的极小实现按端点排列。如果其并的内部不再容纳任何
极小实现，则外侧端点给出一次冲突。反向也成立。
-/

@[expose] public section
namespace Erdos677.SpectrumBridge
open SpectrumBlock SpectrumCorner SpectrumFamily
variable {g a b c d i j : ℕ}

theorem ordered (hg : 1 < g) (h : mass a b = g) : a ≤ b := by
  by_contra! he
  simp [mass,Finset.Icc_eq_empty_of_lt he] at h
  omega

theorem shrink (hg : 1 < g) (h : mass a b = g) :
    ∃ i j, a ≤ i ∧ j ≤ b ∧ Minimal g i j := by
  classical
  have hex : ∃ k, ∃ i j, a ≤ i ∧ j ≤ b ∧ mass i j = g ∧ j + 1 - i = k :=
    ⟨_,a,b,le_rfl,le_rfl,h,rfl⟩
  obtain ⟨i,j,hi,hj,he,hk⟩ := Nat.find_spec hex
  refine ⟨i,j,hi,hj,he,?_⟩
  intro u v hu hv huv
  have h₁ := ordered hg huv
  have h₂ := Nat.find_min' hex (m := v + 1 - u)
    ⟨u,v,hi.trans hu,hv.trans hj,huv,rfl⟩
  omega

theorem outer (h₁ : mass a b = g) (h₂ : mass c d = g)
    (hcb : c ≤ b) (hbd : b < d) :
    mass a d = g := by
  refine Nat.dvd_antisymm (all_dvd.mpr ?_) (h₁.symm.dvd.trans (part le_rfl hbd.le))
  intro z hl hr
  by_cases h : z ≤ b
  · exact (entry hl h).trans h₁.dvd
  · exact (entry (show c ≤ z by omega) hr).trans h₂.dvd

theorem consecutive (hg : 1 < g) (ha : 0 < a) (h₁ : Minimal g a b) (h₂ : Minimal g c d)
    (hac : a < c) (hcb : c ≤ b) (hbd : b < d) :
    Corner g a d ↔ ¬∃ i j, a < i ∧ j < d ∧ Minimal g i j := by
  have hw := outer h₁.1 h₂.1 hcb hbd
  constructor
  · rintro h ⟨u,v,hu,hv,he⟩
    exact h.loss (Nat.dvd_antisymm
      ((part (by omega : a ≤ a + 1) (by omega : d - 1 ≤ d)).trans hw.dvd)
      (he.1.symm.dvd.trans (part hu (by omega))))
  · intro hn
    refine ⟨ha,by omega,?_,?_,?_⟩
    · exact Nat.dvd_antisymm ((part le_rfl (by omega)).trans hw.dvd)
        (h₁.1.symm.dvd.trans (part le_rfl (by omega)))
    · exact Nat.dvd_antisymm ((part (by omega) le_rfl).trans hw.dvd)
        (h₂.1.symm.dvd.trans (part (by omega) le_rfl))
    · intro he
      obtain ⟨i,j,hi,hj,hm⟩ := shrink hg he
      exact hn ⟨i,j,hi,by omega,hm⟩

theorem children (hg : 1 < g) (h : Corner g a b) :
    ∃ i j, a < i ∧ j < b ∧ Minimal g a j ∧ Minimal g i b := by
  obtain ⟨u,j,hu,hj,hl⟩ := shrink hg h.left
  obtain ⟨i,v,hi,hv,hr⟩ := shrink hg h.right
  have hp := h.lt
  have block : ¬∃ s t, a < s ∧ t < b ∧ Minimal g s t := by
    rintro ⟨s,t,hs,ht,he⟩
    exact h.loss (Nat.dvd_antisymm
      ((part (by omega : a ≤ a + 1) (by omega : b - 1 ≤ b)).trans (whole h).dvd)
      (he.1.symm.dvd.trans (part hs (by omega))))
  have h₁ : u = a := by
    by_contra! he
    exact block ⟨u,j,by omega,by omega,hl⟩
  have h₂ : v = b := by
    by_contra! he
    exact block ⟨i,v,hi,by omega,hr⟩
  subst u v
  exact ⟨i,j,hi,by omega,hl,hr⟩

end Erdos677.SpectrumBridge
