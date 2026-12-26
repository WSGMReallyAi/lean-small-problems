module

public import LeanSmallProblems.FairMarginCamp

/-! A common efficient point with all actual strict claims coming
from the complementary group. The second comparison only uses sets
that can be put aside at these particular floors. -/
@[expose] public section
namespace FairMany.Margin
open Set Growing Front Raise Scale Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X Y : I → Set G} {i j : I} {S T : Set I} {h k r : ℕ}
  {A B : Set G}

def Next (u : I → Set G → R) (k r : ℕ) (F : I → Set G) :=
  ∀ i, ∀ C D : Set G, C.ncard = r + 1 → k + r < D.ncard → Available u F i D →
    u i C ≤ u i D

def covered (u : I → Set G → R) (r : ℕ) (X : I → Set G) : Set (I × Set G) :=
  {q | q.2.ncard = r + 1 ∧ u q.1 q.2 ≤ u q.1 (X q.1)}

lemma covered_up (a : Meets u X Y) : covered u r X ⊆ covered u r Y :=
  fun q z ↦ ⟨z.1,z.2.trans (a q.1)⟩

structure Best (u : I → Set G → R) (F : I → Set G) (r h : ℕ) (T : Set I)
    (X : I → Set G) : Prop extends Camp u F h T X where
  po : Efficient u X
  max : ∀ Y, Camp u F h T Y → covered u r X ⊆ covered u r Y → covered u r Y ⊆ covered u r X

lemma next_gap (hu : ∀ i, StrictMono (u i)) (g : ∀ i, Scale.Gap (u i) k) :
    Next u k r F := by
  intro i C D c d _
  rcases (show C.ncard + k ≤ D.ncard by omega).eq_or_lt with v|v
  · exact g _ _ _ v
  exact ((g i).more (hu i) v).le

variable [Finite G] [Finite I]

lemma Camp.claim (x : Camp u F h T X) (z : Limit u F h) (hu : ∀ i, StrictMono (u i))
    (a : Window u k r F) (g : Claim u X k i j A) :
    A.ncard = r + 1 ∧ (X j).ncard = k + r + 1 ∧ j ∈ T := by
  have s := a.expense ((x.pay i).trans_lt g.want)
  have := x.bound z hu a j
  have := g.count
  exact ⟨by omega,by omega,x.big hu a (by omega)⟩

theorem Best.claimant (x : Best u F r h T X) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (a : Window u k r F) (next : Next u k r F)
    (g : Claim u X k i j A) : (X i).ncard = r ∧ i ∉ T := by
  obtain ⟨c,b,d⟩ := x.claim z hu a g
  have e := g.ne hu
  suffices (X i).ncard ≤ r from
    ⟨le_antisymm this (a.paid hu x.pay i),fun p ↦ (a.expense (x.up _ p)).not_ge this⟩
  by_contra! n
  have sub := g.sub.trans (subset_union_right (s := X i))
  obtain ⟨Y,y,l,t,o⟩ := split_stock x.feasible e sub
  have v : ∀ p, p ≠ j → u p (X p) ≤ u p (Y p) := by
    intro p m
    by_cases h : p = i
    · rw [h,l]; exact g.want.le
    rw [o p h m]
  have w : Available u F j (Y j) :=
    ⟨Y,y,Subset.rfl,fun l d ↦ (x.pay l).trans (v l d)⟩
  have s : k + r < (Y j).ncard := by
    have q := ncard_sdiff_add_ncard_of_subset sub
    rw [← t,ncard_union_eq (disjoint_left.mpr fun _ g p ↦ e (x.feasible g p))] at q
    omega
  have jv := a.full hu w s
  have m : Meets u F Y := by
    intro p
    by_cases t : p = j
    · rw [t]; exact jv.le
    exact (x.pay p).trans (v _ t)
  have h' : Improves u F Y T := by
    intro p q
    by_cases t : p = j
    · rw [t]; exact jv
    exact (x.up _ q).trans_le (v _ t)
  have f : Camp u F h T Y := ⟨y,m,z.exact y m x.size h',x.size⟩
  have r' : covered u r X ⊆ covered u r Y := by
    rintro ⟨p,C⟩ ⟨k',g⟩
    refine ⟨k',?_⟩
    by_cases h : p = j
    · subst p; exact next _ _ _ k' s w
    exact g.trans (v p h)
  exact g.want.not_ge (x.max _ f r' (a := (i,A)) ⟨c,by dsimp; rw [l]⟩).2

variable [Nonempty I]

theorem best (hu : ∀ i, StrictMono (u i)) (z : Limit u F h) (r : ℕ)
    (s : supports u F T) (c : T.ncard = h) :
    ∃ X, Best u F r h T X := by
  obtain ⟨Z,w,p,g⟩ := s
  obtain ⟨Y,v,o⟩ := Set.Finite.exists_maximalFor (covered u r) {Y | Camp u F h T Y}
    (by toFinite_tac) ⟨Z,w,p,z.exact w p c g,c⟩
  change Camp u F h T Y at v
  obtain ⟨X,x,_,d,m⟩ := extend hu v.feasible
  exact ⟨X,v.keep z x m,d,fun W q e ↦
    (o (j := W) q ((covered_up m).trans e)).trans (covered_up m)⟩

end FairMany.Margin
