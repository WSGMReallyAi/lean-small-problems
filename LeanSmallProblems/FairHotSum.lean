module

public import LeanSmallProblems.FairHotCharge

/-! Exact accounting for all marked goods and all unused goods. -/
@[expose] public section
namespace FairMany.Hot
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}

/-- The total weighted supply. Each marked item adds b. -/
noncomputable def supply (b : ℕ) (U : Set G) := Nat.card G + b * U.ncard

variable [Fintype I] [Finite G]

lemma account (x : Feasible X) (b : ℕ) (U : Set G) :
    (∑ j, cost b U (X j)) + cost b U (Free X) = supply b U := by
  let P (j) := X j ∩ U
  have p : Feasible P := fun _ _ _ a c ↦ x a.1 c.1
  have d : Disjoint (⋃ j, P j) (Free X ∩ U) := by
    rw [disjoint_left]
    rintro a w t
    obtain ⟨j,g⟩ := mem_iUnion.mp w
    exact t.1 _ g.1
  have e : (⋃ j, P j) ∪ (Free X ∩ U) = U := by
    ext a
    constructor
    · rintro (r|r)
      · obtain ⟨j,g⟩ := mem_iUnion.mp r
        exact g.2
      exact r.2
    intro t
    by_cases w : a ∈ Free X
    · exact Or.inr ⟨w,t⟩
    obtain ⟨j,h⟩ := not_forall_not.mp w
    exact Or.inl (mem_iUnion.mpr ⟨j,h,t⟩)
  have a : (∑ j, (X j ∩ U).ncard) + (Free X ∩ U).ncard = U.ncard := by
    rw [p.sum_sizes,← ncard_union_eq d,e]
  have z := Domain.total x
  unfold cost supply
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← a,mul_add]
  omega

omit [Fintype I] in
lemma balanced [Finite I] (x : Feasible X) (v : ∀ j, Unit b U (X j))
    (s : supply b U = Nat.card I * (b + 1) + k) : cost b U (Free X) = k := by
  let := Fintype.ofFinite I
  have h := account x b U
  unfold Unit at v
  simp only [v,Finset.sum_const,Finset.card_univ,smul_eq_mul,s] at h
  have : Nat.card I = Fintype.card I := Nat.card_eq_fintype_card
  rw [this] at h
  omega

end FairMany.Hot
