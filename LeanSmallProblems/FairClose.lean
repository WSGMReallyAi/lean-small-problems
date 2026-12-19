module

public import LeanSmallProblems.FairPivot
import Mathlib.Tactic.Linarith

/-! Close the equality case with a retained singleton, including ties. -/

@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z Y : I → Set G} {j i w t d c : I} {x : G} {r k p s : ℕ}

/-- A second use of the joint substitution, now reserving the entire
old block of d. The remaining pairs and the two full blocks break ties. -/
theorem Route.close (h : Route u Z Y j w t d c x k r) (hu : ∀ l, StrictMono (u l))
    (access : ∃ l, l ≠ t ∧ u l (Z l) ≤ u l {x})
    (hz : Pivot u Z x r) (hr : 3 ≤ r)
    (up : (Full Z r).ncard = 2 → ∀ l ∉ Full Z r, u l (Z l) < u l (Y l)) : False := by
  have o := h.overlap hu access
  have cap := hz.cap d
  have cnt := ncard_inter_add_ncard_sdiff_eq_ncard (Z d) (Y j)
  rw [inter_comm] at cnt
  have out : ¬ Z d ⊆ Y j := fun a ↦
    (h.refused hu h.path a (h.good.piece d) cap).false
  obtain ⟨y,a,no⟩ := not_subset.mp out
  have := (ncard_pos (by toFinite_tac)).mpr
    (show (Z d \ Y j).Nonempty from ⟨y,a,no⟩)
  have full : (Z d).ncard = r := by omega
  have only := (ncard_le_one (s := Z d \ Y j) (by toFinite_tac)).mp (by omega)
  obtain ⟨i,yi⟩ := h.part.2 y
  have ij : i ≠ j := by rintro rfl; contradiction
  have iw : i ≠ w := by
    intro e
    rw [e,h.single,mem_singleton_iff] at yi
    exact h.active (hz.alloc a (by rw [h.old,yi]; simp))
  have sub : Z d ⊆ Y j ∪ Y i := by
    intro v g
    by_cases b : v ∈ Y j
    · exact .inl b
    exact .inr (by rw [only v ⟨g,b⟩ y ⟨a,no⟩]; exact yi)
  have count := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Z d)
  have size := h.size
  have sep : Disjoint (Z d) (Y j \ Z d) := disjoint_left.mpr fun _ f g ↦ g.2 f
  obtain ⟨b,z,A,role,take,inc,small,pc,gain,tie⟩ :=
    h.joint hu access ij iw sdiff_subset (by omega) sep
  have safe (D) (lt : D ⊂ A) : u d D ≤ u d (Z d) := by
    have ne : A.ncard ≠ 1 := by
      intro e
      obtain ⟨v,f⟩ := ncard_eq_one.mp e
      exact (h.ordinary h.jw _ (inc (show v ∈ A by simp [f])).1 b).not_ge (by rwa [f] at gain)
    exact (pc.2 ne).1 D lt d
  obtain ⟨W,hw,wd,wb,wz,v,rest⟩ := h.patch hu ij iw role take sub (h.good.piece d)
    cap (fun l e ↦ h.low l e d) (inc.trans (sdiff_subset.trans subset_union_left))
    pc small gain (sep.mono_right inc) safe
  have val (l) : u l (Z l) ≤ u l (W l) := by
    by_cases e : l = d
    · rw [e,wd]
    exact v l e
  have eq := hz.opt W hw.toGood (fun l ↦ .inl (hw.cap l)) val
  have old := tie (by rw [← wb]; exact eq _)
  have roles := h.roles
  have jw := h.jw
  have db : d ≠ b := by grind
  have subZ : ({d,b} : Set I) ⊆ Full Z r :=
    insert_subset full (singleton_subset_iff.mpr (by
      change (Z b).ncard = r; rw [← old.1,old.2]))
  have subW : Full W r ⊆ ({d,b} : Set I) := by
    intro l cl
    change (W l).ncard = r at cl
    by_contra e
    by_cases g : l = z
    · rw [g,wz,ncard_singleton] at cl; omega
    have o : l ≠ j ∧ l ≠ i ∧ l ≠ w := by simp at e; grind
    rw [rest l o.1 o.2.1 o.2.2,h.pairs l o.1 o.2.2] at cl
    omega
  have same := eq_of_subset_of_ncard_le subZ
    ((hz.few W hw ⟨z,wz⟩ val).trans (ncard_le_ncard subW))
  have card : (Full Z r).ncard = 2 := by rw [← same,ncard_pair db]
  have sn : Big Z ⊆ ({t} : Set I)ᶜ := fun m g ↦ (h.blocks m).mp g
  have n := h.count.trans (ncard_le_ncard sn)
  rw [ncard_compl,ncard_singleton] at n
  obtain ⟨l,e⟩ := (ncard_pos (s := ({j,i,w} : Set I)ᶜ) (by toFinite_tac)).mp (by
    rw [ncard_compl,ncard_insert_of_notMem (by simp [ij.symm,jw]),ncard_pair iw]; omega)
  have o : l ≠ j ∧ l ≠ i ∧ l ≠ w := by simpa using e
  have strict := up card l (by rw [← same]; simp; grind)
  exact strict.not_ge (by rw [← rest l o.1 o.2.1 o.2.2]; exact eq _)

end FairMany.Growing
