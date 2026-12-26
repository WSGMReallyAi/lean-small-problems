module

public import LeanSmallProblems.FairColdChain
public import LeanSmallProblems.FairMarginGlue
public import LeanSmallProblems.FairMarginCost

/-! Charge individually sufficient goods twice, and all other goods
once. Every payment costs at least two. A maximum reserve cannot
contain any double-priced good if everyone is short. -/
@[expose] public section
namespace FairMany.Cold
open Set Growing Front Ceiling Margin Space

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y W : I → Set G} {i j p q : I} {S T D : Set I}
  {h b k s r : ℕ} {A B : Set G} {a : G}

noncomputable def price (u : I → Set G → R) (F : I → Set G) (A : Set G) :=
  A.ncard + (A ∩ hot u F).ncard

lemma plain (g : A ⊆ cold u F) : price u F A = A.ncard := by
  have w : Disjoint A (hot u F) := disjoint_left.mpr fun _ v ↦ g v
  simp [price,w.inter_eq]

variable [Finite G]

lemma two (v : ∀ j, u j ∅ < u j (F j)) (p : u q (F q) ≤ u q A) :
    2 ≤ price u F A := by
  have n : A.Nonempty := by
    by_contra! a; subst A; exact (v q).not_ge p
  have h := (ncard_pos (by toFinite_tac)).mpr n
  unfold price
  by_cases g : A.ncard = 1
  · obtain ⟨a,rfl⟩ := ncard_eq_one.mp g
    have : a ∈ hot u F := ⟨q,mem_univ _,p⟩
    rw [inter_eq_self_of_subset_left (singleton_subset_iff.mpr this),ncard_singleton]
  omega

section

variable [Fintype I]

lemma account (x : Feasible X) :
    (∑ j, price u F (X j)) + price u F (Free X) = Nat.card G + (hot u F).ncard := by
  let P (j) := X j ∩ hot u F
  have p : Feasible P := fun _ _ _ a b ↦ x a.1 b.1
  have d : Disjoint (⋃ j, P j) (Free X ∩ hot u F) := by
    rw [disjoint_left]
    rintro a w t
    obtain ⟨j,g⟩ := mem_iUnion.mp w
    exact t.1 _ g.1
  have e : (⋃ j, P j) ∪ (Free X ∩ hot u F) = hot u F := by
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
  have a : (∑ j, (X j ∩ hot u F).ncard) + (Free X ∩ hot u F).ncard = (hot u F).ncard := by
    rw [p.sum_sizes,← ncard_union_eq d,e]
  have b := Domain.total x
  unfold price
  rw [Finset.sum_add_distrib]
  omega

lemma minimum (l : Cap u F 1) (v : ∀ j, u j ∅ < u j (F j))
    (g : ∀ j, Short u F j) (x : Feasible X) (p : Meets u F X) :
    Nat.card G + (hot u F).ncard ≤ (∑ j, price u F (X j)) + 1 := by
  have a : Free X ⊆ cold u F := by
    intro b d
    have w := (ncard_pos (by toFinite_tac)).mpr (show (Free X).Nonempty from ⟨b,d⟩)
    exact cold_iff.mpr fun j ↦ l.excludes v x p w d (g j)
  have h := account (u := u) (F := F) x
  rw [plain a] at h
  have := l _ x p
  omega

end

variable [Finite I]

theorem mix (l : Cap u F 1) (v : ∀ j, u j ∅ < u j (F j))
    (g : ∀ j, Short u F j) (x : Large u F k j X) (y : Large u F k i Y)
    (e : i ≠ j) (w : Feasible W) (p : Meets u F W)
    (a : W i = X i) (d : price u F (W j) ≤ 2)
    (o : ∀ r, r ≠ i → r ≠ j → W r = X r ∨ W r = Y r) :
    Nat.card I * 2 + 2 * k ≤ Nat.card G + (hot u F).ncard + 1 := by
  let := Fintype.ofFinite I
  have tx := account (u := u) (F := F) x.part.1
  have ty := account (u := u) (F := F) y.part.1
  have tw := minimum l v g w p
  have h := Margin.sum_replace (w := fun r ↦ price u F (W r))
    (v := fun r ↦ price u F (X r)) (e := fun r ↦ price u F (Y r))
    (b := fun _ ↦ 2) e (by rw [a]) d
    (fun r ↦ ⟨two v (x.base r),two v (y.base r)⟩)
    (fun r f s ↦ (o r f s).imp (congrArg _) (congrArg _))
  simp only [Finset.sum_const,smul_eq_mul,Finset.card_univ,← Nat.card_eq_fintype_card] at h
  have xi : k + 2 ≤ price u F (X j) := by unfold price; rw [x.size]; omega
  have yi : k + 2 ≤ price u F (Y i) := by unfold price; rw [y.size]; omega
  omega

end FairMany.Cold
