module

public import LeanSmallProblems.FairLiftState

/-! Minimize the set of possible missing coordinates, allowing arbitrary
outside floors. Then maximize the outsiders' utility vector. All outside
utilities become constant, including at non-efficient states. -/
@[expose] public section
namespace FairMany.Raise
open Set Growing Front Ladder

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y : I → Set G} {E : Policy I G} {b : Stock I G}
  {A D S T : Set I} {j i : I} {K : I → ℕ}

def Outside (u : I → Set G → R) (A : Set I) (H X : I → Set G) :=
  ∀ i ∉ A, u i (H i) ≤ u i (X i)

structure Point (u : I → Set G → R) (F : I → Set G) (S A : Set I) (H : I → Set G)
    (i : I) (X : I → Set G) : Prop extends State u F S i X where
  inside : i ∈ A
  out : Outside u A H X

structure Closed (u : I → Set G → R) (E : Policy I G) (F : I → Set G)
    (S A : Set I) (H : I → Set G) : Prop where
  sub : A ⊆ S
  start : ∃ i X, Point u F S A H i X
  stay : ∀ ⦃i X⦄, Point u F S A H i X → Efficient u X → E X ⊆ A

structure Lock (u : I → Set G → R) (E : Policy I G) (F : I → Set G)
    (S A : Set I) (H : I → Set G) : Prop extends Closed u E F S A H where
  minimal : ∀ D ⊂ A, ∀ Z, ¬ Closed u E F S D Z
  fixed : ∀ ⦃i X⦄, Point u F S A H i X → ∀ l ∉ A, u l (X l) = u l (H l)

lemma Closed.raise (c : Closed u E F S A H) (x : Point u F S A H i X) :
    Closed u E F S A X := by
  refine ⟨c.sub,⟨i,X,x.toState,x.inside,fun _ _ ↦ le_rfl⟩,?_⟩
  intro j Y y p
  exact c.stay (i := j) ⟨y.toState,y.inside,fun l v ↦ (x.out l v).trans (y.out l v)⟩ p

lemma Lock.escape (c : Lock u E F S A H) (q : D ⊂ A)
    (x : Point u F S A H i X) (d : i ∈ D) :
    ∃ l ∈ D, ∃ Y, Point u F S A H l Y ∧ Efficient u Y ∧ Outside u D X Y ∧
      ∃ j ∈ E Y, j ∈ A \ D := by
  by_contra n
  apply c.minimal D q X
  refine ⟨q.1.trans c.sub,⟨i,X,x.toState,d,fun _ _ ↦ le_rfl⟩,?_⟩
  intro l Y y p j e
  have r : Point u F S A H l Y := ⟨y.toState,q.1 y.inside,fun a v ↦
    (x.out a v).trans (y.out a fun m ↦ v (q.1 m))⟩
  exact by_contradiction fun t ↦ n ⟨l,y.inside,Y,r,p,y.out,j,e,c.stay r p e,t⟩

variable [Finite I] [Finite G]

lemma minimize (c : Closed u E F S T X) : ∃ A H, Lock u E F S A H := by
  obtain ⟨A,⟨W,w⟩,m⟩ := Set.Finite.exists_minimalFor id {A | ∃ Z, Closed u E F S A Z}
    (by toFinite_tac) ⟨T,X,c⟩
  let vec (Z : I → Set G) (l : ↥Aᶜ) := u l (Z l)
  obtain ⟨H,h,v⟩ := Set.Finite.exists_maximalFor vec {Z | Closed u E F S A Z}
    (by toFinite_tac) ⟨W,w⟩
  change Closed u E F S A H at h
  refine ⟨A,H,h,fun D q Z z ↦ q.2 (m (j := D) ⟨Z,z⟩ q.1),?_⟩
  intro i Y y l e
  exact le_antisymm (v (j := Y) (h.raise y) (fun l ↦ y.out l l.property) ⟨l,e⟩) (y.out l e)

variable [Nonempty I]

theorem Game.lock (g : Game u E b F S) (hu : ∀ i, StrictMono (u i)) (s : S.Nonempty) :
    ∃ A H, Lock u E F S A H := by
  obtain ⟨i,e⟩ := s
  obtain ⟨X,x,_⟩ := g.enter hu e
  apply minimize (T := S) (X := F)
  refine ⟨Subset.rfl,⟨i,X,x,e,fun l _ ↦ x.pay l⟩,?_⟩
  intro _ _ y p j a
  exact (g.grant hu y.toState p a).2.1.1

lemma Point.complete (hu : ∀ i, StrictMono (u i)) (x : Point u F S A H i X) :
    ∃ Y, Point u F S A H i Y ∧ Efficient u Y ∧ Meets u X Y := by
  obtain ⟨Y,y,p,t⟩ := Raise.complete hu x.toState
  exact ⟨Y,⟨y,x.inside,fun l e ↦ (x.out l e).trans (t l)⟩,p,t⟩

lemma Lock.shift (c : Lock u E F S A H) (hu : ∀ i, StrictMono (u i))
    (g : Game u E b F S) (x : Point u F S A H i X) (p : Efficient u X) (e : j ∈ E X) :
    j ∈ A \ {i} ∧ ∃ Y, Point u F S A H j Y ∧ Efficient u Y ∧
      ∀ l, l ≠ j → u l (X l) ≤ u l (Y l) := by
  have d := c.stay x p e
  obtain ⟨z,Y,y,q,t⟩ := g.switch hu x.toState p e
  exact ⟨⟨d,z.2⟩,Y,⟨y,d,fun l v ↦ (x.out l v).trans
    (t _ fun h ↦ v (h.symm ▸ d))⟩,q,t⟩

end FairMany.Raise
