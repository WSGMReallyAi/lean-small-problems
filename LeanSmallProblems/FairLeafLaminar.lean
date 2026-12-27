module

public import LeanSmallProblems.FairLeafRing

/-! A simultaneous-demand test independent of the cardinality regime. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T U : Set I}
  {A B : Set G} {k r b s h d : ℕ} {a : G}


variable [Finite I]

omit [Finite I] in
lemma Wants.ne (hu : ∀ i, StrictMono (u i)) (z : q ∈ Wants u X k i) : i ≠ q := by
  obtain ⟨A,a⟩ := z
  exact (a.ne hu).symm

/-- Each member may pass a smaller stock to its successor. -/
lemma laminar_choice (P : I → Set G) (S : Set I)
    (d : ∀ j ∈ S, ∀ l ∈ S, P j ⊆ P l ∨ P l ⊆ P j ∨ Disjoint (P j) (P l)) :
    ∃ Q : I → Set G, (∀ j ∈ S, Q j ⊆ P j ∧ Q j ∈ P '' S) ∧
      ∀ j ∈ S, ∀ l ∈ S, Q j = Q l ∨ Disjoint (Q j) (Q l) := by
  classical
  have pick (j) (s : j ∈ S) :
      ∃ B : Set G, B ⊆ P j ∧ B ∈ P '' S ∧ ∀ A ∈ P '' S, A ⊆ B → B ⊆ A := by
    obtain ⟨B,⟨g,t⟩,p⟩ := Set.Finite.exists_minimalFor id
      {B | B ⊆ P j ∧ B ∈ P '' S} (((toFinite S).image P).subset (fun _ h ↦ h.2))
      ⟨P j,Subset.rfl,j,s,rfl⟩
    exact ⟨B,g,t,fun _ e a ↦ p ⟨a.trans g,e⟩ a⟩
  choose! Q sub f v using pick
  refine ⟨Q,fun i g ↦ ⟨sub i g,f i g⟩,?_⟩
  intro j e l h
  obtain ⟨q,u',s⟩ := f j e
  obtain ⟨r,b,t⟩ := f l h
  have g : Q j ⊆ Q l ∨ Q l ⊆ Q j ∨ Disjoint (Q j) (Q l) := by
    rw [← s,← t]; exact d q u' r b
  rcases g with a|a|a
  · exact Or.inl (a.antisymm (v _ h _ (f _ e) a))
  · exact Or.inl ((v _ e _ (f _ h) a).antisymm a)
  exact Or.inr a

variable [Finite G]

theorem stock_cycle (f : Fails u X k (X i)) (e : (X i).ncard = k + s)
    (g : ∀ q ∈ Wants u X k i, s ≤ (P q).ncard ∧ P q ⊆ X i)
    (d : ∀ j ∈ Wants u X k i, ∀ l ∈ Wants u X k i,
      P j ⊆ P l ∨ P l ⊆ P j ∨ Disjoint (P j) (P l)) :
    ∃ T Q, Batch u X k i T Q ∧ ∀ j ∈ T, ∃ l ∈ T, Q j ⊆ P l := by
  obtain ⟨A,b,q⟩ := exists_subset_card_eq (show s ≤ (X i).ncard by omega)
  obtain ⟨j,a⟩ := Space.strict f e b q
  obtain ⟨R,o,m⟩ := laminar_choice P _ d
  have ss : (Wants u X k i).Nonempty := ⟨j,_,a⟩
  obtain ⟨T,_,Q,t,v⟩ := demands_cycle (X := X) (k := k) (u := u) (i := i) ss m (by
    rintro _ ⟨l,h,rfl⟩
    obtain ⟨z,c,r⟩ := (o _ h).2
    obtain ⟨B,b',d⟩ := exists_subset_card_eq (g _ c).1
    obtain ⟨p,g'⟩ := Space.strict f e (b'.trans (g _ c).2) d
    exact ⟨p,⟨_,g'⟩,B,by rwa [← r],g'⟩)
  refine ⟨T,Q,t,fun j h ↦ ?_⟩
  obtain ⟨l,p,a⟩ := v _ h
  exact ⟨l,p,a.trans (o l ⟨_,t.2.2 l p⟩).1⟩

end FairMany.Retain
