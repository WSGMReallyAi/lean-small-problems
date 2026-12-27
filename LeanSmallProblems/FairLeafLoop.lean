module

public import LeanSmallProblems.FairBalanceMain
public import LeanSmallProblems.FairRelease

/-! A closed finite relation contains a nonempty part covered by its own successors. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T U : Set I}
  {A B : Set G} {k r b s h d : ℕ} {a : G}


variable [Finite I]

/-- Use a finite inclusion-minimal closed set. Every member is
then reached from within the set. -/
lemma ring_of_step {f : I → I} (e : S.Nonempty) (p : ∀ j ∈ S, f j ∈ S) :
    ∃ T ⊆ S, T.Nonempty ∧ ∀ j ∈ T, ∃ l ∈ T, f l = j := by
  obtain ⟨T,⟨sub,a,b⟩,small⟩ := Set.Finite.exists_minimalFor id
    {T | T ⊆ S ∧ T.Nonempty ∧ MapsTo f T T} (by toFinite_tac) ⟨S,Subset.rfl,e,fun _ ↦ p _⟩
  have back : T ⊆ f '' T := small (j := f '' T)
    ⟨b.image_subset.trans sub,a.image _,fun _ h ↦ ⟨_,b.image_subset h,rfl⟩⟩ b.image_subset
  exact ⟨T,sub,a,fun _ h ↦ back h⟩

lemma tree_stop (w : Feasible W) (g : Tree W X {i} (Path W X i ∅))
    (e : T.Nonempty) (a : T ⊆ Path W X i ∅ \ {i}) :
    ∃ j ∈ T, ∀ l ∈ T, ¬ (W j ∩ X l).Nonempty := by
  classical
  have : Nonempty I := ⟨i⟩
  by_contra! r
  choose! f h z using r
  obtain ⟨V,c,m,d⟩ := ring_of_step e h
  have b : V = ∅ := by
    apply no_cycle w (disjoint_empty _) g (c.trans a)
    intro j u
    obtain ⟨l,o,rfl⟩ := d j u
    exact ⟨l,o,z l (c o)⟩
  exact m.ne_empty b

end FairMany.Retain
