module

public import LeanSmallProblems.FairBetween

/-! Switching two disjoint-package allocations on components.
A shared good joins at most two labels. The count holds on every
union of final components, including ones specified after the merge. -/
@[expose] public section
namespace FairMany.Swap
open Set Growing

variable {I G : Type*} {X Y : I → Set G} {O T : Set I} {P : Set G}
  {f : I → I} {i j : I}

def Closed (f : I → I) (O T : Set I) :=
  ∀ ⦃l⦄, l ∈ T → ∀ ⦃q⦄, q ∈ O → f q = f l → q ∈ T

def edges (X Y : I → Set G) (P : Set G) (T : Set I) :=
  P ∩ (Items X T ∩ Items Y T)

structure Grouping (X Y : I → Set G) (O : Set I) (P : Set G) (f : I → I) : Prop where
  together : ∀ ⦃x⦄, x ∈ P → ∀ ⦃i⦄, i ∈ O → x ∈ X i → ∀ ⦃j⦄, j ∈ O → x ∈ Y j → f i = f j
  cost : ∀ T ⊆ O, Closed f O T → T.ncard ≤ (f '' T).ncard + (edges X Y P T).ncard

lemma Grouping.flip (h : Grouping X Y O P f) : Grouping Y X O P f := by
  refine ⟨fun _ e _ i a _ j b ↦ (h.together e j b i a).symm,?_⟩
  intro T s c
  simpa only [edges,inter_comm (Items X T)] using h.cost T s c

open Classical in
noncomputable def merge (f : I → I) (i j : I) (a : I) : I :=
  if f a = f i then f j else f a

lemma merge_eq (f : I → I) (i j : I) : merge f i j i = merge f i j j := by
  simp [merge]

lemma merge_back (c : Closed (merge f i j) O T) : Closed f O T := by
  intro a h b g e
  exact c h g (by unfold merge; split_ifs <;> grind)

variable [Finite I]

lemma merge_size (f : I → I) (i j : I) (T : Set I) :
    (f '' T).ncard ≤ (merge f i j '' T).ncard + 1 := by
  have sub : f '' T ⊆ insert (f i) (merge f i j '' T) := by
    rintro _ ⟨a,z,rfl⟩
    by_cases e : f a = f i
    · exact Or.inl e
    exact Or.inr ⟨a,z,by simp [merge,e]⟩
  exact (ncard_le_ncard sub).trans (ncard_insert_le _ _)

omit [Finite I] in
lemma merge_away (p : i ∉ T) (e : i ∈ O) (c : Closed (merge f i j) O T) :
    f '' T ⊆ merge f i j '' T := by
  rintro _ ⟨a,z,rfl⟩
  have n : f a ≠ f i := fun t ↦ p (merge_back c z e t.symm)
  exact ⟨a,z,by simp [merge,n]⟩

variable [Finite G]

lemma Grouping.join (h : Grouping X Y O P f) (p : Feasible X) (q : Feasible Y)
    {x : G} (new : x ∉ P) (a : i ∈ O) (u : x ∈ X i) (b : j ∈ O) (v : x ∈ Y j) :
    Grouping X Y O (insert x P) (merge f i j) := by
  refine ⟨?_,?_⟩
  · intro y e l r s m t z
    rcases mem_insert_iff.mp e with eq|g
    · subst y
      rw [p s u,q z v,merge_eq]
    have := h.together g r s t z
    unfold merge
    split_ifs <;> grind
  intro T sub c
  have r := h.cost T sub (merge_back c)
  by_cases e : i ∈ T
  · have t := c e b (merge_eq f i j).symm
    have a : x ∉ edges X Y P T := fun p ↦ new p.1
    have z : insert x (edges X Y P T) ⊆ edges X Y (insert x P) T := by
      rintro y (rfl|g)
      · exact ⟨mem_insert _ _,⟨i,e,u⟩,⟨j,t,v⟩⟩
      exact ⟨Or.inr g.1,g.2⟩
    have inc := ncard_le_ncard z
    rw [ncard_insert_of_notMem a] at inc
    have := merge_size f i j T
    omega
  have up : edges X Y P T ⊆ edges X Y (insert x P) T :=
    fun _ g ↦ ⟨Or.inr g.1,g.2⟩
  exact r.trans (Nat.add_le_add (ncard_le_ncard (merge_away e a c)) (ncard_le_ncard up))

theorem group (p : Feasible X) (q : Feasible Y) (O : Set I) (P : Set G) :
    ∃ f, Grouping X Y O P f := by
  classical
  induction P, toFinite P using Set.Finite.induction_on with
  | empty => exact ⟨id,fun _ t ↦ t.elim,fun _ _ _ ↦ by simp⟩
  | @insert x P e _ ih =>
    obtain ⟨f,h⟩ := ih
    by_cases z : x ∈ Items X O ∩ Items Y O
    · obtain ⟨⟨i,a,u⟩,⟨j,b,v⟩⟩ := z
      exact ⟨_,h.join p q e a u b v⟩
    refine ⟨f,?_,?_⟩
    · intro y g i a u j b v
      rcases mem_insert_iff.mp g with rfl|r
      · exact (z ⟨⟨i,a,u⟩,⟨j,b,v⟩⟩).elim
      exact h.together r a u b v
    intro T s c
    exact (h.cost _ s c).trans (Nat.add_le_add_left (ncard_le_ncard
      (show edges X Y P T ⊆ edges X Y (insert x P) T from fun _ g ↦ ⟨Or.inr g.1,g.2⟩)) _)

end FairMany.Swap
