module

public import LeanSmallProblems.FairLeafPaid

/-! Priority inside S bounds every failure outside S using only the realizable charges. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T U : Set I}
  {A B : Set G} {k r b s h d : ℕ} {a : G}

variable {p : I → ℕ}
open Ceiling

variable [Finite I] [Finite G]

lemma panel_small (hu : ∀ j, StrictMono (u j))
    (b : Enough u F i (k + 1)) (x : Panel u F S X)
    (s : S.Nonempty) (d : i ∉ S) : (X i).ncard ≤ k + 1 := by
  by_contra! h
  obtain ⟨B,r,t⟩ := exists_subset_card_eq h.le
  exact (x.outside hu s d ⟨r,fun p ↦ h.not_ge ((ncard_le_ncard p).trans t.le)⟩).not_ge
    (b B t ⟨X,x.part.1,r,fun j _ ↦ x.base j⟩)

theorem Paid.inside (c : Paid u F p) (hu : ∀ j, StrictMono (u j))
    (b : ∀ j, Enough u F j (k + 1)) (x : Panel u H S X)
    (s : S.Nonempty) (o : ∀ j ∉ S, 0 < p j) (l : Meets u F H)
    (v : ∀ j ∉ S, H j = F j) (f : Fails u X k (X i)) : i ∈ S := by
  by_contra e
  have h : Enough u H i (k + 1) := by
    intro A a g
    rw [v _ e]
    exact b i A a (g.lower l)
  have m : Meets u F X := fun j ↦ (l j).trans (x.base j)
  have g (j) : (X j).Nonempty :=
    (ncard_pos (by toFinite_tac)).mp ((Nat.zero_le _).trans_lt (c X x.part.1 m j))
  obtain ⟨j,A,d⟩ := some_claim hu f
  have := o _ (panel_claim hu h x g e d)
  have := panel_small hu h x s e
  have := c.claim hu (b _) x.part.1 m d
  have := d.count
  omega

end FairMany.Retain
