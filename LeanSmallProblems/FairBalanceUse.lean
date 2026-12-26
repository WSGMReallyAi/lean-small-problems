module

public import LeanSmallProblems.FairReservePath

/-! Exact item counts for two arbitrary partial allocations. All terms
apart from the total supply, headcount and sizes of proposed packages
are nonnegative. The old allocation need not be on a frontier. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F W X Y V P Q : I → Set G} {i j q : I} {D E S T U : Set I}
  {Z A B : Set G} {m n k h d r s t : ℕ}

open Swap

noncomputable def Excess (W : I → Set G) (D : Set I) : ℕ :=
  (Items W D).ncard - D.ncard

lemma items_agree (a : ∀ j ∈ D, W j = X j) : Items W D = Items X D := by
  ext z
  constructor
  · rintro ⟨j,d,e⟩
    exact ⟨j,d,by rwa [← a j d]⟩
  rintro ⟨j,d,e⟩
  exact ⟨j,d,by rwa [a j d]⟩

variable [Finite G]

lemma excess_eq (w : Feasible W) (e : ∀ j, (W j).Nonempty) (D : Set I) :
    (Items W D).ncard = D.ncard + Excess W D :=
  (Nat.add_sub_of_le (items_bound w (fun j _ ↦ e j))).symm

lemma items_cut (x : Feasible X) (c : T ⊆ D) :
    (Items X D).ncard = (Items X (D \ T)).ncard + (Items X T).ncard := by
  have y := ncard_union_eq (items_dis x (show Disjoint (D \ T) T from
    disjoint_left.mpr fun _ h ↦ h.2))
  rwa [← items_union,sdiff_union_of_subset c] at y

lemma Revert.total (y : Revert u W X Y D) :
    (Free Y).ncard + (Items W D).ncard + (Items X Dᶜ).ncard = Nat.card G := by
  have a := Domain.stock_count y.feasible D
  rwa [items_agree y.back,items_agree (D := Dᶜ) y.stay] at a

variable [Finite I]

theorem excess_zero (x : Feasible X) (v : ∀ j, (X j).Nonempty) :
    Excess X D = 0 ↔ ∀ j ∈ D, (X j).ncard = 1 := by
  constructor
  · intro a j e
    have g := items_cut x (singleton_subset_iff.mpr e)
    rw [single_items] at g
    have t := ncard_sdiff_add_ncard_of_subset (singleton_subset_iff.mpr e)
    rw [ncard_singleton] at t
    have := excess_eq x v D
    have := excess_eq x v (D \ {j})
    have := (ncard_pos (by toFinite_tac)).mpr (v j)
    omega
  intro f
  simp [Excess,items_exact x D 1 f]

/-- Same old and new cut, any target group, including partial new allocations. -/
theorem Revert.balance (y : Revert u W X Y D) (w : Feasible W) (x : Feasible X)
    (e : ∀ j, (W j).Nonempty) (f : ∀ j, (X j).Nonempty) (a : T ⊆ D) :
    (Free Y).ncard + Nat.card G + T.ncard =
      (Items X T).ncard + (Free W).ncard + Nat.card I +
      Excess W Dᶜ + Excess X (D \ T) + (Free X).ncard := by
  have := Domain.stock_count w D
  have := Domain.stock_count x D
  have := y.total
  have := ncard_add_ncard_compl D
  have := ncard_sdiff_add_ncard_of_subset a
  have := items_cut x a
  have := excess_eq w e Dᶜ
  have := excess_eq x f (D \ T)
  omega

theorem Revert.one (y : Revert u W X Y D) (w : Feasible W) (x : Feasible X)
    (e : ∀ j, (W j).Nonempty) (v : ∀ j, u j ∅ < u j (W j))
    (a : i ∈ D) (g : Meets u W X) :
    (Free Y).ncard + Nat.card G + 1 =
      (X i).ncard + (Free W).ncard + Nat.card I +
      Excess W Dᶜ + Excess X (D \ {i}) + (Free X).ncard := by
  simpa [single_items] using y.balance w x e (Axis.positive v g) (singleton_subset_iff.mpr a)

end FairMany.Retain
