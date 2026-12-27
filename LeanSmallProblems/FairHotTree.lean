module

public import LeanSmallProblems.FairHotTrade

/-! On the saturated tree a closed class cannot contain an ordinary block. -/
@[expose] public section
namespace FairMany.Hot
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}

variable [Finite I] [Finite G]

theorem Sink.no_tree (c : Sink u W (Trade W X i) S)
    (w : Desk u F U b ∅ W) (x : Row u F X U k b i) (e : Meets u W X)
    (p : 0 < b) (g : Tree W X {i} (Path W X i ∅))
    (h : ∀ l ∉ Path W X i ∅, (W l).ncard = 1)
    (d : j ∈ S) (a : Plain b U (W j)) : False := by
  let D := Path W X i ∅
  have t : j ∈ D := by
    by_contra v
    have := h j v
    have := a.1
    omega
  let T := S ∩ (D \ {i})
  have next (q) (y : q ∈ S) (z : q ∈ D) : ∃ l ∈ T, (W q ∩ X l).Nonempty := by
    by_contra n
    have sub : W q ⊆ X i := by
      intro v o
      obtain ⟨l,f⟩ := x.part.2 v
      by_cases l' : l = i
      · exact l' ▸ f
      have m : (W q ∩ X l).Nonempty := ⟨v,o,f⟩
      have r := (c q y l _ (tree_trade w x p g h z l' m) (e l)).1
      exact (n ⟨l,⟨r,force_closed q z l (notMem_empty _) m,l'⟩,m⟩).elim
    have l : (W q).ncard = b + 1 := by
      rw [← cost_free (b := b) (x.cold.mono_left sub)]
      exact w.fit q (notMem_empty _)
    obtain ⟨l,r⟩ := Space.strict x.fail x.size sub l
    have v := (e l).trans_lt r.want
    exact v.not_ge (c _ y _ _ (Or.inl rfl) v.le).2
  obtain ⟨l,f,_⟩ := next j d t
  obtain ⟨q,r,v⟩ := tree_stop w.good g (show T.Nonempty from ⟨l,f⟩) inter_subset_right
  obtain ⟨l,f,m⟩ := next q r.1 r.2.1
  exact v l f m

end FairMany.Hot
