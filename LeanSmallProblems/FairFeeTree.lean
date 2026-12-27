module

public import LeanSmallProblems.FairFeeTouch

/-! An ending vertex either makes a strict offer or continues along the saturated tree. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

variable [Finite I] [Fintype G]

theorem Closed.no_tree
    (c : Closed (obj u F p) W (Offer W X p w i) (Path W X i ∅ ∪ Cheapest p) S)
    (a : Desk u F p w ∅ W) (x : Row u F X p w k i) (e : Meets (obj u F p) W X)
    (v : ∀ j, 0 < p j) (g : Tree W X {i} (Path W X i ∅))
    (h : ∀ l ∉ Path W X i ∅, (W l).ncard = 1)
    (b : (S ∩ Path W X i ∅).Nonempty) : False := by
  let D := Path W X i ∅
  let T := S ∩ (D \ {i})
  have next (q) (y : q ∈ S) (z : q ∈ D) : ∃ l ∈ T, (W q ∩ X l).Nonempty := by
    by_contra n
    have sub : W q ⊆ X i := by
      intro u o
      obtain ⟨l,f⟩ := x.part.2 u
      by_cases l' : l = i
      · exact l' ▸ f
      have m : (W q ∩ X l).Nonempty := ⟨u,o,f⟩
      have d : l ∈ D := force_closed q z l (notMem_empty _) m
      have r := (c q y l (Or.inl d) _ (tree_offer a x v g h z l' m) (e l)).1
      exact (n ⟨l,⟨r,d,l'⟩,m⟩).elim
    have t := (a.fit q (notMem_empty _)).plain (x.cold.mono_left sub)
    obtain ⟨A,j,l⟩ := exists_subset_card_eq (show p i + 1 ≤ (W q).ncard by
      rw [t]; exact Nat.add_le_add_right (x.low q) _)
    obtain ⟨l,r⟩ := Space.strict x.fail x.size (j.trans sub) l
    have u := rise e (x.cheap r) r.want
    have offer : Offer W X p w i q l A := ⟨(x.claim r).2,_,Or.inl rfl,j⟩
    exact u.not_ge (c _ y _ (Or.inr (x.cheap r)) _ offer u.le).2
  obtain ⟨j,d,t⟩ := b
  obtain ⟨l,f,_⟩ := next j d t
  obtain ⟨q,r,v⟩ := tree_stop a.good g (show T.Nonempty from ⟨l,f⟩) inter_subset_right
  obtain ⟨l,f,m⟩ := next q r.1 r.2.1
  exact v l f m

end FairMany.Fee
