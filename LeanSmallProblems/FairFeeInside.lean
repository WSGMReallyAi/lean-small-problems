module

public import LeanSmallProblems.FairFeeBudget

/-! A failure outside the priority group would mark every item in its bundle. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

variable [Fintype I] [Fintype G]

theorem Rule.inside [Nonempty I] (r : Rule u F p w k) (hu : ∀ j, StrictMono (u j))
    (x : Panel u H (Cheapest p) X) (l : Meets u F H) (v : ∀ j ∉ Cheapest p, H j = F j)
    (f : Fails u X k (X i)) : i ∈ Cheapest p := by
  by_contra e
  have h : Enough u H i (k + 1) := by
    intro A a g
    rw [v _ e]
    exact r.base.cap i A a (g.lower l)
  have m : Meets u F X := fun j ↦ (l j).trans (x.base j)
  have t : (X i).ncard = k + 1 :=
    (panel_small hu h x (cheapest_nonempty p) e).antisymm (fail_large hu f)
  have g (z) (a : z ∈ X i) : z ∈ marked w := by
    obtain ⟨q,d⟩ := Space.strict f t (singleton_subset_iff.mpr a) (ncard_singleton _)
    have := (r.due hu x.part.1 m d).1
    rw [one] at this
    have off := panel_claim hu h x (r.ne m) e d
    have b : 0 < p q := lt_of_not_ge fun z ↦ off fun _ ↦ z.trans (Nat.zero_le _)
    exact lt_of_lt_of_le b (by omega)
  have c := r.high _ x.part.1 m i t (fun {_} ↦ g _)
  have := (r.allow x.part.1 m i).1
  unfold cost at this
  omega

lemma Rule.removal (r : Rule u F p w k) (hu : ∀ j, StrictMono (u j))
    (x : Feasible X) (m : Meets u F X) (f : Fails u X k (X i)) (l : i ∈ Cheapest p)
    (a : A ⊆ X i) (d : A.ncard = k) : p i + 1 + cost w A ≤ cost w (X i) := by
  have := ncard_sdiff_add_ncard_of_subset a
  obtain ⟨q,g⟩ := Space.strict f
    (show (X i).ncard = k + (X i \ A).ncard by omega) sdiff_subset rfl
  have := (r.due hu x m g).1
  have := l q
  have e := add (w := w) (show Disjoint (X i \ A) A from disjoint_left.mpr fun _ h ↦ h.2)
  rw [sdiff_union_of_subset a] at e
  omega

end FairMany.Fee
