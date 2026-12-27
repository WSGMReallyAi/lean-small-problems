module

public import LeanSmallProblems.FairFeeCost

/-! Weighted census for a set of agents and for the whole market. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

variable [Fintype G]

lemma group (w : G → ℕ) (x : Feasible X) (s : Finset I) :
    cost w (Items X (s : Set I)) = ∑ j ∈ s, cost w (X j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have y : Items X ∅ = ∅ := by ext; simp [Items]
    simp [y,cost,extra]
  | @insert j s h ih =>
    have d : Disjoint ({j} : Set I) (s : Set I) := disjoint_singleton_left.mpr h
    have v : (↑(insert j s) : Set I) = {j} ∪ (s : Set I) := by ext; simp
    rw [v,items_union,add (items_dis x d),single_items,ih,Finset.sum_insert h]

variable [Fintype I]

lemma total (w : G → ℕ) (x : Feasible X) :
    (∑ j, cost w (X j)) + cost w (Free X) = Nat.card G + ∑ a, w a := by
  classical
  have d : Disjoint (Items X univ) (Free X) := by
    rw [disjoint_left]
    rintro a ⟨j,_,v⟩ t
    exact t _ v
  have e : Items X univ ∪ Free X = univ := by
    apply eq_univ_of_forall
    intro a
    by_cases f : ∃ j, a ∈ X j
    · exact .inl ⟨f.choose,mem_univ _,f.choose_spec⟩
    exact .inr (not_exists.mp f)
  rw [← group w x Finset.univ,Finset.coe_univ,← add d,e]
  simp [cost,extra]

lemma norm (p : I → ℕ) :
    ∑ j, (p j + 1) = Nat.card I + ∑ j, p j := by
  simp [Finset.sum_add_distrib,Nat.card_eq_fintype_card,add_comm]

end FairMany.Fee
