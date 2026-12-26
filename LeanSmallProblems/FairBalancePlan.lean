module

public import LeanSmallProblems.FairBalanceUse

/-! The reserve of a three-way choice is determined by the same cut.
A prescribed group need not be disjoint from the target group here. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F W X Y V P Q : I → Set G} {i j q : I} {D E S T U : Set I}
  {Z A B : Set G} {m n k h d r s t : ℕ}

open Swap

def Thin (W X : I → Set G) (S T D : Set I) : Prop :=
  (∀ j ∉ D, (W j).ncard = 1) ∧ (∀ j ∈ (D ∪ T) \ S, (X j).ncard = 1) ∧ Free X = ∅

noncomputable def Credit (W X : I → Set G) (S T D : Set I) : ℕ :=
  Excess W Dᶜ + Excess X ((D ∪ T) \ S) + (Free X).ncard

variable [Finite I] [Finite G]

theorem credit_zero (w : Feasible W) (x : Feasible X)
    (e : ∀ j, (W j).Nonempty) (f : ∀ j, (X j).Nonempty) :
    Credit W X S T D = 0 ↔ Thin W X S T D := by
  simp only [Credit,Thin,Nat.add_eq_zero_iff,excess_zero w e,excess_zero x f,
    ncard_eq_zero (s := Free X) (by toFinite_tac),mem_compl_iff,and_assoc]

theorem Plan.reserve (y : Plan W X P T D Y) (w : Feasible W) (x : Feasible X)
    (e : ∀ j, (W j).Nonempty) (f : ∀ j, (X j).Nonempty) (b : Disjoint D T)
    (c : S ⊆ D ∪ T) :
    (Free Y).ncard + Nat.card G + S.ncard + (Items P T).ncard =
      (Items X S).ncard + (Free W).ncard + Nat.card I + T.ncard + Credit W X S T D := by
  have := Domain.stock_count w D
  have := Domain.stock_count x (D ∪ T)
  have := y.balance b
  have := ncard_add_ncard_compl D
  have := ncard_sdiff_add_ncard_of_subset c
  have := ncard_union_eq b
  have := items_cut x c
  have := excess_eq w e Dᶜ
  have := excess_eq x f ((D ∪ T) \ S)
  unfold Credit
  omega

/-- A single desired residual. Its size cancels. -/
theorem Plan.actual (y : Plan W X (fun _ ↦ A) {q} D Y) (w : Feasible W) (x : Feasible X)
    (v : ∀ j, u j ∅ < u j (W j)) (g : Meets u W X) (a : q ∉ D) (b : i ∈ D)
    (l : Scale.Claim u X k q i A) :
    (Free Y).ncard + Nat.card G =
      Nat.card I + k + (Free W).ncard + Credit W X {i} {q} D := by
  have t := y.reserve w x (Axis.positive v (show Meets u W W from fun _ ↦ le_rfl))
    (Axis.positive v g) (disjoint_singleton_right.mpr a)
    (singleton_subset_iff.mpr (Or.inl b : i ∈ D ∪ {q}))
  rw [single_items,single_items,ncard_singleton,ncard_singleton] at t
  have := l.count
  omega

theorem Plan.tight (y : Plan W X (fun _ ↦ A) {q} D Y) (w : Feasible W) (x : Feasible X)
    (v : ∀ j, u j ∅ < u j (W j)) (g : Meets u W X) (a : q ∉ D) (b : i ∈ D)
    (l : Scale.Claim u X k q i A) :
    (Free Y).ncard + Nat.card G = Nat.card I + k + (Free W).ncard ↔
      Thin W X {i} {q} D := by
  rw [y.actual w x v g a b l,← credit_zero w x
    (Axis.positive v (show Meets u W W from fun _ ↦ le_rfl)) (Axis.positive v g)]
  omega

theorem Plan.limit (y : Plan W X (fun _ ↦ A) {q} D Y) (w : Stage u r W)
    (x : Feasible X) (g : Meets u W X) (a : q ∉ D) (b : i ∈ D)
    (l : Scale.Claim u X k q i A) :
    Nat.card I + k + Credit W X {i} {q} D < Nat.card G := by
  have v := y.meet g (by rintro j (rfl : j = q); exact (g _).trans l.want.le)
  have z := w.strict y.1 v (i := q) (by rw [y.2.1 q rfl]; exact (g q).trans_lt l.want)
  have h := y.actual w.feasible x w.live g a b l
  rw [w.left] at h
  omega

end FairMany.Retain
