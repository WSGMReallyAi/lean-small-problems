module

public import LeanSmallProblems.FairDomainVector

/-! Exact payment for simultaneous replacements. Every person outside
the group retains their old package, including all actual utilities. -/
@[expose] public section
namespace FairMany.Domain
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y W P Q : I → Set G} {i j q : I} {S T D E J U : Set I}
  {Z A B : Set G} {C K : I → Set G → Prop} {d : I → ℕ} {s t h r b k : ℕ}

def source (X : I → Set G) (D : Set I) (Z : Set G) :=
  (Free X ∪ Items X D) \ Z

lemma stock_same (x : Witness C Z X) (D : Set I) :
    ∃ Y, Witness (rest C D) (Z ∪ Items X D) Y ∧ Free Y = Free X ∪ Items X D ∧
      Disjoint (Free X) (Items X D) ∧ ∀ i ∉ D, Y i = X i := by
  have b : Witness (pinned C D X) Z X :=
    ⟨x.1,x.2.1,fun i ↦ ⟨x.2.2 i,fun _ ↦ rfl⟩⟩
  exact (remove b).2

theorem exchange (x : Witness C Z X) (a : Allowed K D P Z)
    (w : ∀ i ∉ D, K i (X i)) (r : Items P D ⊆ Free X ∪ Items X D) :
    ∃ Y, Witness K Z Y ∧ (∀ i ∈ D, Y i = P i) ∧ (∀ i ∉ D, Y i = X i) ∧
      Free Y = (Free X ∪ Items X D) \ Items P D ∧
      Disjoint (Free X) (Items X D) ∧ Disjoint (Free Y) (Items P D) := by
  obtain ⟨V,v,t,d,h⟩ := stock_same x D
  have f : Witness (rest K D) (Z ∪ Items P D) V := by
    refine ⟨v.1,union_subset (subset_union_left.trans v.2.1) (by rwa [t]),?_⟩
    exact fun i ↦ ⟨fun z ↦ by rw [h i z]; exact w i z,(v.2.2 i).2⟩
  obtain ⟨Y,y,z,u',g⟩ := add a f
  refine ⟨Y,⟨y.1,y.2.1,fun i ↦ (y.2.2 i).1⟩,fun i ↦ (y.2.2 i).2,
    fun i b ↦ (g i b).trans (h i b),?_,d,u'⟩
  rw [← t,z]
  ext a
  exact ⟨fun p ↦ ⟨Or.inl p,disjoint_left.mp u' p⟩,fun p ↦ p.1.resolve_right p.2⟩

variable [Finite G]

theorem count_exchange (x : Witness C Z X) (a : Allowed K D P Z)
    (w : ∀ i ∉ D, K i (X i)) (r : Items P D ⊆ Free X ∪ Items X D) :
    ∃ Y, Witness K Z Y ∧ (∀ i ∈ D, Y i = P i) ∧ (∀ i ∉ D, Y i = X i) ∧
      (Free Y).ncard + (Items P D).ncard = (Free X).ncard + (Items X D).ncard := by
  obtain ⟨Y,y,t,o,e,d,_⟩ := exchange x a w r
  have z := ncard_sdiff_add_ncard_of_subset r
  rw [← e,ncard_union_eq d] at z
  exact ⟨Y,y,t,o,z⟩

theorem swap (x : Witness (pay u F S) Z X)
    (v : U \ D ⊆ gains u F S X) (w : Allowed (ask u F (any I G) S U) D P Z)
    (r : Items P D ⊆ Free X ∪ Items X D) :
    ∃ Y, Witness (pay u F S) Z Y ∧ U ⊆ gains u F S Y ∧
      (∀ i ∈ D, Y i = P i) ∧ (∀ i ∉ D, Y i = X i) ∧
      (Free Y).ncard + (Items P D).ncard = (Free X).ncard + (Items X D).ncard := by
  obtain ⟨Y,y,t,g,b⟩ := count_exchange x w
    (fun i z ↦ ⟨x.2.2 i,trivial,fun e ↦ v ⟨e,z⟩⟩) r
  obtain ⟨p,_,a⟩ := ask_iff.mp y
  exact ⟨Y,p,a,t,g,b⟩

theorem L.price (l : L u F S U Z r) (x : Witness (pay u F S) Z X)
    (v : U \ D ⊆ gains u F S X) (w : Allowed (ask u F (any I G) S U) D P Z)
    (b : Items P D ⊆ Free X ∪ Items X D) :
    (Free X).ncard + (Items X D).ncard ≤ r + (Items P D).ncard := by
  obtain ⟨Y,y,m,_,_,t⟩ := swap x v w b
  have := l.top _ (can_iff.mpr ⟨Y,y,m,le_rfl⟩)
  omega

theorem L.flat (l : L u F S T Z r) (x : Witness (pay u F S) Z X)
    (e : (Free X).ncard = r) (d : T ⊆ U)
    (v : U \ D ⊆ gains u F S X) (w : Allowed (ask u F (any I G) S U) D P Z)
    (b : Items P D ⊆ Free X ∪ Items X D)
    (f : (Items P D).ncard ≤ (Items X D).ncard) :
    L u F S U Z r ∧ (Items P D).ncard = (Items X D).ncard ∧ Gives u F S U D Z P r := by
  obtain ⟨Y,y,m,g,_,t⟩ := swap x v w b
  have a := l.top _ (can_iff.mpr ⟨Y,y,d.trans m,le_rfl⟩)
  have b' : Gives u F S U D Z P r := gives_iff.mpr ⟨Y,y,m,g,by omega⟩
  exact ⟨⟨b'.toCan,fun _ u' ↦ l.top _ (u'.mono d Subset.rfl le_rfl)⟩,by omega,b'⟩

theorem gap (l : L u F S T Z r) (l' : L u F S U Z s)
    (x : Witness (pay u F S) Z X) (e : (Free X).ncard = r) (d : T ⊆ U)
    (v : U \ D ⊆ gains u F S X) (w : Allowed (ask u F (any I G) S U) D P Z)
    (b : Items P D ⊆ Free X ∪ Items X D) :
    (r - s) + (Items X D).ncard ≤ (Items P D).ncard := by
  have := l.antitone l' d Subset.rfl
  have := l'.price x v w b
  omega

end FairMany.Domain
