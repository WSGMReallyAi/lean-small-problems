module

public import LeanSmallProblems.FairBalancePlan

/-! Forward closure with a set of exempt recipients. Every forced
nonroot has at least one incoming transferred good. This works with
no assumptions on values or on the total number of goods. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F W X Y V P Q : I → Set G} {i j q : I} {D E S T U : Set I}
  {Z A B : Set G} {m n k h d r s t : ℕ}

open Swap

def Held (W X : I → Set G) (S D : Set I) := Items X S ∩ Items W D

def Link (W X : I → Set G) (D : Set I) (j : I) := X j ∩ Items W D

lemma force_mono (b : U ⊆ T) (f : Disjoint S T) :
    Force W X T S ⊆ Force W X U S \ T := by
  refine force_in (disjoint_left.mpr fun _ p ↦ p.2) (fun _ a ↦
    ⟨force_start a,disjoint_left.mp f a⟩) ?_
  exact fun i a j h z ↦ ⟨force_closed _ a.1 _ (fun c ↦ h (b c)) z,h⟩

lemma parent (a : Disjoint S T) (h : j ∈ Force W X T S \ S) :
    ∃ l ∈ Force W X T S, l ≠ j ∧ (W l ∩ X j).Nonempty := by
  let D := Force W X T S
  have e : Disjoint D T := force_avoid a
  by_contra g
  have t : D ⊆ D \ {j} := by
    apply force_in (e.mono_left sdiff_subset)
      (fun i r ↦ ⟨force_start r,show i ≠ j from fun p ↦ h.2 (p ▸ r)⟩)
    intro i d q v z
    refine ⟨force_closed _ d.1 _ v z,?_⟩
    rintro (rfl : q = j)
    exact g ⟨i,d.1,d.2,z⟩
  exact (t h.1).2 rfl

lemma links (a : Disjoint S T) (j) (h : j ∈ Force W X T S \ S) :
    (Link W X (Force W X T S) j).Nonempty := by
  obtain ⟨l,d,_,z,p,b⟩ := parent a h
  exact ⟨z,b,l,d,p⟩

lemma link_ok (x : Feasible X) : Feasible (Link W X D) :=
  fun _ _ _ a b ↦ x a.1 b.1

lemma link_items (x : Feasible X) :
    Items (Link W X D) (D \ S) ⊆ Items W D \ Items X S := by
  rintro z ⟨j,t,e,g⟩
  refine ⟨g,?_⟩
  rintro ⟨l,h,q⟩
  exact t.2 (x q e ▸ h)

variable [Finite I] [Finite G]

theorem force_edge (x : Feasible X) (a : Disjoint S T) :
    (Force W X T S).ncard ≤
      (Items W (Force W X T S) \ Items X S).ncard + S.ncard := by
  have m := items_bound (link_ok x) (links (W := W) a)
  have v := ncard_le_ncard (link_items (W := W) (D := Force W X T S) (S := S) x)
  have := ncard_sdiff_add_ncard_of_subset (force_start (W := W) (X := X) (S := S) (T := T))
  omega

noncomputable def Loss (W X : I → Set G) (S D : Set I) :=
  (Items W D \ Items X S).ncard + S.ncard - D.ncard

theorem held_count (w : Feasible W) (e : ∀ j, (W j).Nonempty)
    (c : D.ncard ≤ (Items W D \ Items X S).ncard + S.ncard) :
    (Held W X S D).ncard + (Free W).ncard + Nat.card I + Excess W Dᶜ + Loss W X S D =
      Nat.card G + S.ncard := by
  have := Domain.stock_count w D
  have := excess_eq w e Dᶜ
  have := ncard_add_ncard_compl D
  have h := ncard_inter_add_ncard_sdiff_eq_ncard (Items W D) (Items X S)
  rw [inter_comm] at h
  unfold Held Loss
  omega

theorem force_count (w : Feasible W) (x : Feasible X) (e : ∀ j, (W j).Nonempty)
    (a : Disjoint S T) :
    (Held W X S (Force W X T S)).ncard + (Free W).ncard + Nat.card I +
      Excess W (Force W X T S)ᶜ + Loss W X S (Force W X T S) = Nat.card G + S.ncard :=
  held_count w e (force_edge x a)

end FairMany.Retain
