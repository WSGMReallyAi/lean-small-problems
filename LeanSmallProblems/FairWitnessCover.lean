module

public import LeanSmallProblems.FairOfferMain

/-! The goods meeting all weak demands of an arbitrary group also
have to pay for part of every failure. Every observer is charged at
most once, even when many observers want the same residual package. -/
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

variable {U₀ Z₀ : Set G}

def Covers (u : I → Set G → R) (F : I → Set G) (S : Set I) (A : Set G) : Prop :=
  ∀ j ∈ S, ∀ B : Set G, u j (F j) ≤ u j B → (B ∩ A).Nonempty

lemma covers_iff (hu : ∀ j, StrictMono (u j)) :
    Covers u F S A ↔ ∀ j ∈ S, u j Aᶜ < u j (F j) := by
  refine ⟨fun h j d ↦ lt_of_not_ge fun g ↦ ?_,fun h j d B g ↦ ?_⟩
  · obtain ⟨x,l,r⟩ := h j d _ g
    exact l r
  by_contra n
  have s : B ⊆ Aᶜ := fun x t y ↦ n ⟨x,t,y⟩
  exact (h j d).not_ge (g.trans ((hu j).monotone s))

variable [Finite G]

lemma Covers.count (h : Covers u F S A) (x : Feasible X) (m : Meets u F X)
    (t : T ⊆ S) :
    T.ncard ≤ (Items X T ∩ A).ncard := by
  choose f v w using fun j : T ↦ h j (t j.property) _ (m _)
  have a : Function.Injective f := fun j l d ↦ Subtype.ext (x (v j) (d.symm ▸ v l))
  have b : range f ⊆ Items X T ∩ A := by
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨j,j.property,v j⟩,w j⟩
  have r := ncard_le_ncard b
  rwa [ncard_range_of_injective a,Nat.card_coe_set_eq] at r

theorem Covers.stock (c : Covers u F S A) (x : Feasible X) (m : Meets u F X)
    (t : T ⊆ S) (o : i ∉ T) :
    T.ncard + (X i ∩ A).ncard ≤ A.ncard := by
  have b : (Items X T ∩ A) ∪ (X i ∩ A) ⊆ A := union_subset inter_subset_right inter_subset_right
  have d : Disjoint (Items X T ∩ A) (X i ∩ A) := by
    apply disjoint_left.mpr
    rintro z ⟨⟨j,e,g⟩,_⟩ ⟨r,_⟩
    exact o (x g r ▸ e)
  have r := ncard_le_ncard b
  rw [ncard_union_eq d] at r
  exact (Nat.add_le_add_right (c.count x m t) _).trans r

omit [Finite G] in
lemma Covers.protect (c : Covers u F S A) (x : Fails u X k (X i)) (m : Meets u F X)
    (hu : ∀ j, StrictMono (u j)) (t : ∀ j, j ≠ i → j ∉ S → j ∈ T) :
    k < (X i ∩ A).ncard + amount u F T (X i) := by
  obtain ⟨D,d,e,h⟩ := (amount_le (F := F) (S := T) (A := X i) hu).mp le_rfl
  by_contra! b
  refine x ⟨_,union_subset inter_subset_left d,(ncard_union_le (X i ∩ A) D).trans
    (by omega),fun j ↦ ?_⟩
  by_cases f : j = i
  · subst j
    exact (hu i).monotone sdiff_subset
  refine le_trans ?_ (m j)
  by_cases s : j ∈ S
  · exact le_of_not_ge fun g ↦ by
      obtain ⟨z,⟨r,a⟩,p⟩ := c j s _ g
      exact a (.inl ⟨r,p⟩)
  exact ((hu j).monotone (sdiff_subset_sdiff Subset.rfl subset_union_right)).trans (h j (t j f s))

theorem Covers.bill (c : Covers u F S A) (hu : ∀ j, StrictMono (u j))
    (x : Feasible X) (m : Meets u F X) (b : Fails u X k (X i))
    (o : i ∉ S) (t : ∀ j, j ≠ i → j ∉ S → j ∈ T) :
    k + S.ncard < A.ncard + amount u F T (X i) := by
  have := c.stock x m Subset.rfl o
  have := c.protect b m hu t
  omega

end FairMany.Tariff
