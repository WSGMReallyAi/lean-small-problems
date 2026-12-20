module

public import LeanSmallProblems.FairAccessEmpty
public import LeanSmallProblems.FairLabelOptimal

/-! Positive deletion budgets for arbitrary personal lists in the pair model. -/
@[expose] public section
namespace FairMany.PairBlock
open Set

variable {G I : Type*} {k l b : ℕ} {D : I → PairBlock G k} {C : Set G}
  {E : I × Bool → Set G} [Finite G] [Finite I]

/-- Used only if both members of every pair have the same singleton list. -/
noncomputable def personalSurplus (E : I × Bool → Set G) : ℕ :=
  ∑ᶠ x : G, ({g | E (g,true) = {x}}.ncard - 2)

omit [Finite G] [Finite I] in
lemma Supply.singleton_lists (s : Supply D C) (lists : ∀ i, E i ⊆ C)
    (all : ∀ i, (E i).Nonempty) (no : ¬ CanPair E) :
    ∃ D' : I → PairBlock G k, Supply D' C ∧ personal D E = market D' ∧
      personalSurplus E = surplus D' := by
  choose f h using fun g ↦ all (g,true)
  have eq (g) (i : Bool) : E (g,i) = {f g} := by
    obtain ⟨y,t⟩ := all (g,false)
    have e : f g = y := by_contra fun n ↦ no ⟨g,_,h g,y,t,n⟩
    subst y
    cases i
    · exact Subset.antisymm (fun x m ↦ mem_singleton_iff.mpr
        (by_contra fun n ↦ no ⟨g,_,h g,x,m,Ne.symm n⟩)) (singleton_subset_iff.mpr t)
    exact Subset.antisymm (fun x m ↦ mem_singleton_iff.mpr
      (by_contra fun n ↦ no ⟨g,x,m,_,t,n⟩)) (singleton_subset_iff.mpr (h g))
  have out (g) : f g ∉ (D g).M := fun a ↦ disjoint_left.mp (s.sep g) a (lists _ (h g))
  let D' g := (D g).retag (f g) (out g)
  refine ⟨D',⟨fun g ↦ lists _ (h g),s.sep,s.apart,s.cover⟩,?_,?_⟩
  · funext ⟨g,i⟩ A
    change (D g).listed (E (g,i)) i A = _
    rw [eq]
    exact (D g).listed_retag (out g) i A
  simp [personalSurplus,eq,surplus,multiplicity,labelOf,D',retag]

variable [Nonempty I]

theorem Supply.personal_iff (s : Supply D C) (hk : 0 < k) (lists : ∀ i, E i ⊆ C)
    (hb : 0 < b) (pos : 0 < l) :
    Solves D E b l ↔ k < l ∨ (∃ i, E i = ∅) ∨ CanPair E ∨
      C.ncard ≤ 2 * k * personalSurplus E := by
  by_cases empty : ∃ i, E i = ∅
  · refine iff_of_true ?_ (.inr (.inl empty))
    obtain ⟨⟨a,j⟩,no⟩ := empty
    obtain ⟨X,p,po,f⟩ := s.empty_list hk lists no
    exact ⟨X,p,po,fun j _ _ ↦ ⟨∅,empty_subset _,by simp,fun i _ ↦ by
      rw [sdiff_empty]; exact f i j⟩⟩
  have all (i) : (E i).Nonempty := ne_empty_iff_nonempty.mp (fun n ↦ empty ⟨i,n⟩)
  by_cases hi : k < l
  · obtain ⟨a⟩ := ‹Nonempty I›
    exact iff_of_true (s.above hk lists ⟨(a,true),all _⟩ hi) (.inl hi)
  by_cases yes : CanPair E
  · exact iff_of_true (s.matched hk lists yes pos) (.inr (.inr (.inl yes)))
  obtain ⟨D',p,e,t⟩ := s.singleton_lists lists all yes
  simp only [hi,empty,yes,false_or,Solves,e,t]
  exact p.label_iff hk (by omega) hb

theorem Supply.personal_guarantee (s : Supply D C) (hk : 0 < k) (lists : ∀ i, E i ⊆ C)
    (hb : 0 < b) (pos : 0 < l) (le : (4 * k + 1) * C.ncard ≤ 2 * k * Nat.card I) :
    Solves D E b l := by
  apply (s.personal_iff hk lists hb pos).mpr
  by_contra! bad
  obtain ⟨_,p,_,t⟩ := s.singleton_lists lists
    bad.2.1 bad.2.2.1
  have h := le.trans (Nat.mul_le_mul_left _ p.surplus_range.1)
  rw [← t] at h
  nlinarith [bad.2.2.2]

end FairMany.PairBlock
