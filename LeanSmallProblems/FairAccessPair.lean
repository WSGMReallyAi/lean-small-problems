module

public import LeanSmallProblems.FairAccessRank

/-! Extension from a full-list solution whose occupied slots all
retain an approved good. No restriction on Pareto challengers. -/
@[expose] public section
namespace FairMany.PairBlock
open Set

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {C : Set G}
  {E F X : I × Bool → Set G} {l b : ℕ} [Finite G]

def Solves (D : I → PairBlock G k) (E : I × Bool → Set G) (b l : ℕ) :=
  ∃ X, Partitioned X ∧ Efficient (personal D E) X ∧ Observers b l X (contours (personal D E) X)

def CanPair (E : I × Bool → Set G) :=
  ∃ g, ∃ x ∈ E (g,true), ∃ y ∈ E (g,false), x ≠ y

theorem Supply.transfer (s : Supply D C) (lists : ∀ i, E i ⊆ C)
    (po : Efficient (exchangeable D C) X)
    (keep : Kept D C F X) (ok : ∀ i, (F i).Nonempty → (F i ∩ E i).Nonempty)
    (fair : UniformEF l (exchangeable D C) X) :
    Efficient (personal D E) X ∧ UniformEF l (personal D E) X := by
  have down (i) (A) : personal D E i A ≤ exchangeable D C i A := by
    unfold personal exchangeable
    rw [← (D i.1).listed_pool (s.mark _)]
    exact (D i.1).listed_le _ inter_subset_left
      (fun m ↦ m.mono (inter_subset_inter Subset.rfl (lists i))) le_rfl
  have up (i) : exchangeable D C i (X i) ≤ personal D E i (X i) := by
    unfold personal exchangeable
    rw [← (D i.1).listed_pool (s.mark _)]
    apply (D i.1).listed_le _ inter_subset_left _ le_rfl
    rw [keep.2]
    exact fun m ↦ (ok i m).mono (inter_subset_inter
      ((keep.2 i).symm.subset.trans inter_subset_left) Subset.rfl)
  constructor
  · intro Y f t i
    exact (down i _).trans ((po Y f (fun j ↦ (up j).trans ((t j).trans (down j _))) i).trans
      (up i))
  intro j
  obtain ⟨R,h,n,t⟩ := fair j
  exact ⟨R,h,n,fun i ↦ (down i _).trans ((t i).trans (up i))⟩

variable [Finite I]

theorem Supply.matched (s : Supply D C) (hk : 0 < k) (lists : ∀ i, E i ⊆ C)
    (yes : CanPair E) (pos : 0 < l) : Solves D E b l := by
  classical
  obtain ⟨g,x,h,y,t,ne⟩ := yes
  let send (z : G) := (g,decide (z = x))
  let F (i : I × Bool) := {z | z ∈ C ∧ send z = i}
  have e : Shares C F := ⟨fun _ _ _ u v ↦ u.2.symm.trans v.2,fun _ _ p ↦ p.1,
    fun z m ↦ ⟨send z,m,rfl⟩⟩
  have good (i) : (F (g,i) ∩ E (g,i)).Nonempty := by
    cases i
    · exact ⟨y,⟨lists _ t,by simp [send,ne.symm]⟩,t⟩
    exact ⟨x,⟨lists _ h,by simp [send]⟩,h⟩
  have eq (j i) (m : (F (j,i)).Nonempty) : j = g := by
    obtain ⟨z,_,v⟩ := m
    exact (congrArg Prod.fst v).symm
  have both : Together F := by
    intro j
    by_cases n : j = g
    · subst j; exact iff_of_true ((good true).mono inter_subset_left)
        ((good false).mono inter_subset_left)
    exact iff_of_false (fun m ↦ n (eq j true m)) (fun m ↦ n (eq j false m))
  obtain ⟨X,p,po,m,f⟩ := s.realize e both hk
  have ok : ∀ i, (F i).Nonempty → (F i ∩ E i).Nonempty := by
    rintro ⟨j,i⟩ u; rw [eq j i u]; exact good i
  obtain ⟨v,w⟩ := s.transfer lists po m ok f
  exact ⟨X,p,v,common_observers w pos⟩

theorem Supply.above (s : Supply D C) (hk : 0 < k) (lists : ∀ i, E i ⊆ C)
    (t : ∃ i, (E i).Nonempty) (hi : k < l) : Solves D E b l := by
  classical
  obtain ⟨j,x,m⟩ := t
  let F (i : I × Bool) := {z | z ∈ C ∧ j = i}
  have e : Shares C F := ⟨fun _ _ _ u v ↦ u.2.symm.trans v.2,fun _ _ p ↦ p.1,
    fun z h ↦ ⟨j,h,rfl⟩⟩
  obtain ⟨X,p,po,stay,f⟩ := s.large e hk
  have ok : ∀ i, (F i).Nonempty → (F i ∩ E i).Nonempty := by
    rintro i ⟨_,_,rfl⟩
    exact ⟨x,⟨lists _ m,rfl⟩,m⟩
  obtain ⟨v,w⟩ := s.transfer lists po stay ok f
  exact ⟨X,p,v,common_observers w hi⟩

end FairMany.PairBlock
