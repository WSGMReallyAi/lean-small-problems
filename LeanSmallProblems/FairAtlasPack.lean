module

public import LeanSmallProblems.FairDemandOrder

/-! Packing strict improvement requests from different points of a Pareto frontier. -/
@[expose] public section
namespace FairMany.Atlas
open Set

abbrev Plan (I G : Type) := I → Set G
abbrev Ranks (I G : Type) := Plan I G → I → ℕ
abbrev Requests (I G : Type) := Plan I G → I → Set G → Prop

variable {I G : Type} {P : Set (Plan I G)} {w : Ranks I G} {E : Requests I G}
  {X Y Z : Plan I G} {i : I} {A B : Set G}

/-- Besides prescribed comparisons, only moves to a higher listed bundle
and single-item extensions of a listed bundle need to be checked. -/
def Ticket (P : Set (Plan I G)) (w : Ranks I G) (E : Requests I G)
    (X : Plan I G) (i : I) (A : Set G) :=
  E X i A ∨ (∃ g ∉ X i, A = insert g (X i)) ∨
    ∃ Y ∈ P, w X i < w Y i ∧ A = Y i

def Forced (P : Set (Plan I G)) (w : Ranks I G) (E : Requests I G)
    (X : Plan I G) (i : I) (A : Set G) :=
  ∃ Y ∈ P, w X i ≤ w Y i ∧ ∃ B ⊆ A, Ticket P w E Y i B

def lower (P : Set (Plan I G)) (w : Ranks I G) (E : Requests I G)
    (X : Plan I G) (i : I) := {A | ¬ Forced P w E X i A}

/-- The common upper point may depend on the entire disjoint family. -/
def Packs (P : Set (Plan I G)) (w : Ranks I G) (E : Requests I G) :=
  ∀ (S : Set I) (o : I → Plan I G) (D : Plan I G), Feasible D →
    (∀ i ∈ S, o i ∈ P ∧ Ticket P w E (o i) i (D i)) →
    ∃ Y ∈ P, ∀ i ∈ S, w (o i) i < w Y i

lemma Forced.mono (a : Forced P w E X i A) (sub : A ⊆ B) (le : w Z i ≤ w X i) :
    Forced P w E Z i B := by
  obtain ⟨Y,h,t,C,c,b⟩ := a
  exact ⟨Y,h,le.trans t,C,c.trans sub,b⟩

lemma assigned (h : X ∈ P) (a : E X i A) : Forced P w E X i A :=
  ⟨X,h,le_rfl,A,Subset.rfl,.inl a⟩

lemma higher (h : X ∈ P) (a : Y ∈ P) (e : w X i < w Y i) : Forced P w E X i (Y i) :=
  ⟨X,h,le_rfl,Y i,Subset.rfl,.inr (.inr ⟨Y,a,e,rfl⟩)⟩

lemma step (h : X ∈ P) (s : X i ⊂ A) : Forced P w E X i A := by
  obtain ⟨g,a,b⟩ := not_subset.mp s.2
  exact ⟨X,h,le_rfl,insert g (X i),insert_subset a s.1,.inr (.inl ⟨g,b,rfl⟩)⟩

theorem Packs.cover [Finite G] [Finite I] (h : Packs P w E) (y : Feasible Y) :
    ∃ X ∈ P, ∀ i, Y i ∈ lower P w E X i := by
  classical
  let A i := {X | X ∈ P ∧ ∃ B ⊆ Y i, Ticket P w E X i B}
  let S := {i | (A i).Nonempty}
  have get (i) : ∃ (Z : Plan I G) (B : Set G), B ⊆ Y i ∧
      (i ∈ S → (Z ∈ P ∧ Ticket P w E Z i B) ∧ ∀ X ∈ A i, w X i ≤ w Z i) := by
    by_cases a : i ∈ S
    · obtain ⟨Z,⟨z,B,b,t⟩,m⟩ := Set.Finite.exists_maximalFor
        (fun X ↦ w X i) (A i) (toFinite _) a
      exact ⟨Z,B,b,fun _ ↦ ⟨⟨z,t⟩,fun X x ↦ le_of_not_gt fun l ↦ l.not_ge (m x l.le)⟩⟩
    exact ⟨Y,∅,empty_subset _,fun c ↦ False.elim (a c)⟩
  choose o D sub k using get
  obtain ⟨X,x,l⟩ := h S o D (fun i j _ a b ↦ y (sub i a) (sub j b))
    (fun i a ↦ (k i a).1)
  refine ⟨X,x,?_⟩
  rintro i ⟨Z,z,e,B,b,u⟩
  have q : Z ∈ A i := ⟨z,B,b,u⟩
  have r : i ∈ S := ⟨Z,q⟩
  exact (l i r).not_ge (e.trans ((k i r).2 Z q))

end FairMany.Atlas
