module

public import LeanSmallProblems.FairOfferStock

/-! The cost of excluding components is at most one per component.
Each additional target good or each missing good of supply enlarges
the offer by one. -/
@[expose] public section
namespace FairMany.Tariff
open Set Growing Front Scarf Plateau
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {p : I → Set G → ℝ} {w v : I → ℝ} {L : ℝ} {P : (I → Set G) → I → Prop}
  {K : I → ℕ} {k b d r t : ℕ}
variable {V : I → I → Set G} {a : I → I} {e : ℝ}

variable {D E : Set I} {Q U : I → Set G}
open Retain
open Swap
variable {f : I → I} {s : ℕ}

lemma offer_compl : Offer X W i j Dᶜ = Offer X W i j D := by
  have h (a b : I) : Same Dᶜ a b ↔ Same D a b := by
    simp only [Same,mem_compl_iff]; tauto
  ext
  simp only [Offer,mem_ofPred_eq,h]

variable [Finite I] [Finite G]

theorem opportunity (x : Partitioned X) (w : Feasible W)
    (v : ∀ l, (W l).Nonempty) (c : Stable X W i j D)
    (a : j ∈ D) (t : D.ncard ≤ (Links X W i j D).ncard + r) :
    Nat.card I + (X i).ncard + (W j).ncard ≤
      Nat.card G + r + (X i ∩ Items W Dᶜ).ncard + (X i ∩ W j).ncard := by
  have u := links_count x w v c.compl (show j ∉ Dᶜ from fun g ↦ g a)
  have s : Links X W i j D ∪ Links X W i j Dᶜ ⊆ Outside X W i j :=
    fun _ b ↦ b.elim And.left And.left
  have h := ncard_le_ncard s
  rw [ncard_union_eq (links_disjoint x.1 disjoint_compl_right)] at h
  have := ncard_add_ncard_compl D
  have := ncard_union_add_ncard_inter (X i) (W j)
  have := ncard_add_ncard_compl (X i ∪ W j)
  unfold Outside at h
  omega

theorem opening (x : Partitioned X) (w : Feasible W)
    (v : ∀ l, (W l).Nonempty) (c : Stable X W i j D)
    (a : j ∈ D) (t : D.ncard ≤ (Links X W i j D).ncard + r)
    (p : i ∈ D ∨ Disjoint (X i) (W j)) :
    Nat.card I + (X i).ncard + (W j).ncard ≤
      Nat.card G + r + (Offer X W i j D).ncard := by
  have f := opportunity x w v c a t
  have b : X i ∩ Items W Dᶜ ⊆ Offer X W i j D := by
    rw [← offer_compl]
    exact from_side w (show j ∉ Dᶜ from fun g ↦ g a)
  rcases p with p|p
  · have g := ncard_le_ncard (union_subset b (from_common w (iff_of_true p a)))
    have z : Disjoint (X i ∩ Items W Dᶜ) (X i ∩ W j) :=
      disjoint_left.mpr fun _ h y ↦ apart w (show j ∉ Dᶜ from fun g ↦ g a) h.2 y.2
    rw [ncard_union_eq z] at g
    omega
  have := ncard_le_ncard b
  rw [disjoint_iff_inter_eq_empty.mp p,ncard_empty] at f
  omega

lemma both_fibre (h : Linked X W i j f) (x : Feasible X) (w : Feasible W)
    (t : (Fibre f i).ncard ≤ (Links X W i j (Fibre f i)).ncard + r) :
    let D := Fibre f i ∪ Fibre f j
    Stable X W i j D ∧ D.ncard ≤ (Links X W i j D).ncard + (r + 1) := by
  have z : Swap.Closed f univ (Fibre f i ∪ Fibre f j) :=
    fun _ u _ _ g ↦ u.imp (fun l ↦ g.trans l) (fun l ↦ g.trans l)
  refine ⟨h.stable z x w,?_⟩
  by_cases e : f i = f j
  · have a : Fibre f j = Fibre f i := by ext; simp [Fibre,e]
    rw [a,union_self]
    omega
  have g : Disjoint (Fibre f i) (Fibre f j) :=
    disjoint_left.mpr fun r a b ↦ e ((show f r = f i from a).symm.trans b)
  have b : Links X W i j (Fibre f i) ∪ Links X W i j (Fibre f j) ⊆
      Links X W i j (Fibre f i ∪ Fibre f j) := by
    unfold Links edges
    rw [items_union,items_union]
    grind
  have p := ncard_le_ncard b
  rw [ncard_union_eq (links_disjoint x g)] at p
  have := h.fibre j
  rw [ncard_union_eq g]
  omega

end FairMany.Tariff
