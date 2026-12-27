module

public import LeanSmallProblems.FairFeeEdge

/-! Census with a single blank position at an arbitrary rate. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

variable {bill : I → ℕ} {tax : G → ℕ}

variable [Fintype I] [Fintype G]

lemma Blank.stock (y : Blank u F W X Y bill tax {q})
    (a : Nat.card G + ∑ z, tax z = Nat.card I + ∑ j, bill j + k) :
    (Free Y).ncard = k + (bill q + 1) := by
  classical
  have e (j) : cost tax (Y j) + (if j = q then bill q + 1 else 0) = bill j + 1 := by
    by_cases c : j = q
    · subst j; simp [y.zero q rfl,cost,extra]
    rw [ite_eq_right c,Nat.add_zero]; exact (y.fit _ c).eq
  have t := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ ↦ e j)
  rw [Finset.sum_add_distrib,norm] at t
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at t
  have d := total tax y.good
  rw [plain y.keep,a] at d
  omega

lemma Blank.gate (y : Blank u F W X Y bill tax {q}) (x : Row u F X bill tax k i)
    (s : ∀ j ∈ Path W X i {q}, Y j = W j)
    (a : Nat.card G + ∑ z, tax z = Nat.card I + ∑ j, bill j + k) (r : Rule u F bill tax k)
    (m : Nat.card G ≤ Nat.card I + 2 * k) (n : i ≠ q) (t : q ∈ Path W X i ∅) :
    (Gate W X i {q}).ncard ≤ k := by
  let D := Path W X i {q}
  have d := Domain.stock_count y.good D
  rw [items_agree (D := D) (X := W) s] at d
  have h : q ∈ Dᶜ := fun h ↦ disjoint_left.mp (path_cut n) h rfl
  have slack : (Dᶜ \ {q}).ncard ≤ (Items Y Dᶜ).ncard := by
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
  have g := exits (W := W) x.part.1 (T := {q}) (S := {i}) (disjoint_singleton_left.mpr n)
    (by rintro l (rfl : l = q); exact Hot.contact t n)
  change D.ncard + _ ≤ (Items W D \ Items X {i}).ncard + _ at g
  have v := ncard_inter_add_ncard_sdiff_eq_ncard (Items W D) (Items X {i})
  rw [inter_comm] at v
  change (Items X {i} ∩ Items W D).ncard ≤ k
  simp only [ncard_singleton] at c g
  have := ncard_add_ncard_compl D
  have := y.stock a
  omega

end FairMany.Fee
