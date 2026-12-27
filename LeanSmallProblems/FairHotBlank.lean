module

public import LeanSmallProblems.FairHotSplice

/-! Exact cardinality of the unused supply after leaving one position open. -/
@[expose] public section
namespace FairMany.Hot
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}

variable [Finite I] [Finite G]

lemma Blank.stock (y : Blank u F W X Y U b {q})
    (a : supply b U = Nat.card I * (b + 1) + k) :
    (Free Y).ncard = k + (b + 1) := by
  classical
  let := Fintype.ofFinite I
  have e (j) : cost b U (Y j) + (if j = q then b + 1 else 0) = b + 1 := by
    by_cases c : j = q
    · subst j; simp [y.zero q rfl,cost]
    rw [ite_eq_right c,Nat.add_zero]; exact y.fit _ c
  have t := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ ↦ e j)
  simp [Finset.sum_add_distrib] at t
  have d := account y.good b U
  have : Nat.card I = Fintype.card I := Nat.card_eq_fintype_card
  rw [cost_free y.keep,a,this] at d
  omega

lemma Blank.gate (y : Blank u F W X Y U b {q}) (x : Row u F X U k b i)
    (s : ∀ j ∈ Path W X i {q}, Y j = W j)
    (a : supply b U = Nat.card I * (b + 1) + k) (r : Rule u F U k b)
    (m : Nat.card G ≤ Nat.card I + 2 * k) (n : i ≠ q) :
    (Gate W X i {q}).ncard ≤ k := by
  let D := Path W X i {q}
  have d := Domain.stock_count y.good D
  rw [items_agree (D := D) (X := W) s] at d
  have h : q ∈ Dᶜ := fun h ↦ disjoint_left.mp (path_cut n) h rfl
  have t : (Dᶜ \ {q}).ncard ≤ (Items Y Dᶜ).ncard := by
    refine le_trans (items_bound (O := Dᶜ \ {q}) y.good ?_) ?_
    · intro j v
      by_contra! g
      have := y.pay j v.2
      rw [g] at this
      exact (r.base.pos _).not_ge this
    refine ncard_le_ncard ?_
    rintro _ ⟨j,v,p⟩
    exact ⟨j,v.1,p⟩
  have c := ncard_sdiff_add_ncard_of_subset (singleton_subset_iff.mpr h)
  have g := force_edge (W := W) x.part.1 (T := {q}) (S := {i}) (disjoint_singleton_left.mpr n)
  change D.ncard ≤ (Items W D \ Items X {i}).ncard + _ at g
  have v := ncard_inter_add_ncard_sdiff_eq_ncard (Items W D) (Items X {i})
  rw [inter_comm] at v
  change (Items X {i} ∩ Items W D).ncard ≤ k
  rw [ncard_singleton] at c g
  have := ncard_add_ncard_compl D
  have := y.stock a
  have := r.mark
  omega

end FairMany.Hot
