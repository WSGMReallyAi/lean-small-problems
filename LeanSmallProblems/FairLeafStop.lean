module

public import LeanSmallProblems.FairLeafLoop

/-! Omitting any nonroot in the equality tree releases a terminal old package. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T U : Set I}
  {A B : Set G} {k r b s h d : ℕ} {a : G}


def Ends (W X : I → Set G) (i : I) :=
  {l | l ∈ Path W X i ∅ \ {i} ∧ W l ⊆ X i}

lemma path_le (a : i ∉ T) (c : U ⊆ T) :
    Path W X i T ⊆ Path W X i U :=
  fun _ h ↦ (force_mono c (disjoint_singleton_left.mpr a) h).1

lemma follows (w : Feasible W) (g : Tree W X {i} (Path W X i ∅))
    (a : i ∉ T) (l' : l ∈ Path W X i ∅) (p : l ∉ Path W X i T)
    (e : j ∈ Path W X i ∅ \ {i}) (t : (W l ∩ X j).Nonempty) :
    j ∉ Path W X i T := by
  intro v
  obtain ⟨y,b,_,c⟩ := parent (W := W) (X := X)
    (disjoint_singleton_left.mpr a) (j := j) ⟨v,e.2⟩
  have d := path_le a (empty_subset _) (W := W) (X := X) b
  exact p ((tree_unique w g e d l' c t) ▸ b)

variable [Finite I]

theorem stop (w : Feasible W) (g : Tree W X {i} (Path W X i ∅))
    (d : q ∈ Path W X i ∅) (n : q ≠ i) :
    ∃ l ∈ Ends W X i, l ∉ Path W X i {q} := by
  let T := Path W X i ∅ \ Path W X i {q}
  have e : T.Nonempty := ⟨q,d,fun p ↦ disjoint_left.mp
    (path_cut n.symm) p (mem_singleton q)⟩
  have v : T ⊆ Path W X i ∅ \ {i} := fun _ h ↦
    ⟨h.1,fun c ↦ h.2 (force_start c)⟩
  obtain ⟨l,t,b⟩ := tree_stop w g e v
  refine ⟨l,⟨v t,?_⟩,t.2⟩
  intro a h
  by_contra r
  have y : a ∈ Items W (Path W X i ∅) \ Items X {i} :=
    ⟨⟨l,t.1,h⟩,by rwa [single_items]⟩
  rw [← g.2] at y
  obtain ⟨j,s,j',_⟩ := y
  have o : (W l ∩ X j).Nonempty := ⟨a,h,j'⟩
  exact b j ⟨s.1,follows w g (T := {q}) n.symm t.1 t.2 s o⟩ o

end FairMany.Retain
