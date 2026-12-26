module

public import LeanSmallProblems.FairOfferSupply
public import LeanSmallProblems.FairCost

/-! Minimum common deletions for arbitrary groups, measured
against a single vector of lower bounds. -/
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

noncomputable def amount (u : I → Set G → R) (F : I → Set G) (S : Set I) (A : Set G) :=
  trimCost (fun i : S ↦ u i) (fun i ↦ F i) A

theorem amount_le (hu : ∀ i, StrictMono (u i)) :
    amount u F S A ≤ k ↔ ∃ D ⊆ A, D.ncard ≤ k ∧ ∀ j ∈ S, u j (A \ D) ≤ u j (F j) := by
  unfold amount
  rw [trimCost_le_iff (u := fun i : S ↦ u i) (fun i ↦ (hu i).monotone)]
  exact ⟨fun ⟨D,d,e,h⟩ ↦ ⟨D,d,e,fun j g ↦ h ⟨j,g⟩⟩,
    fun ⟨D,d,e,h⟩ ↦ ⟨D,d,e,fun j ↦ h _ j.property⟩⟩

lemma amount_cap (hu : ∀ i, StrictMono (u i)) (F : I → Set G) (S : Set I) (A : Set G) :
    amount u F S A ≤ A.ncard := by
  refine (amount_le hu).mpr ⟨A,Subset.rfl,le_rfl,fun j _ ↦ (hu j).monotone ?_⟩
  rw [sdiff_self]
  exact empty_subset _

lemma amount_mono (hu : ∀ i, StrictMono (u i)) (F : I → Set G) (A : Set G) (z : S ⊆ T) :
    amount u F S A ≤ amount u F T A := by
  obtain ⟨D,d,e,h⟩ := (amount_le (S := T) (F := F) (A := A) hu).mp le_rfl
  exact (amount_le hu).mpr ⟨D,d,e,fun j g ↦ h _ (z g)⟩

lemma amount_union (hu : ∀ i, StrictMono (u i)) (F : I → Set G) (A : Set G) (S T : Set I) :
    amount u F (S ∪ T) A ≤ amount u F S A + amount u F T A := by
  obtain ⟨D,d,e,h⟩ := (amount_le (S := S) (F := F) (A := A) hu).mp le_rfl
  obtain ⟨E,a,b,c⟩ := (amount_le (S := T) (F := F) (A := A) hu).mp le_rfl
  refine (amount_le hu).mpr ⟨D ∪ E,union_subset d a,
    (ncard_union_le _ _).trans (Nat.add_le_add e b),?_⟩
  rintro j (g|g)
  · exact ((hu j).monotone (sdiff_subset_sdiff Subset.rfl subset_union_left)).trans (h _ g)
  exact ((hu j).monotone (sdiff_subset_sdiff Subset.rfl subset_union_right)).trans (c _ g)

variable [Finite G]

theorem amount_layer (hu : ∀ i, StrictMono (u i)) :
    amount u F S A + t ≤ A.ncard ↔
      ∃ B ⊆ A, B.ncard = t ∧ ∀ j ∈ S, u j B ≤ u j (F j) := by
  constructor
  · intro l
    obtain ⟨D,d,e,h⟩ := (amount_le (F := F) (S := S) (A := A) hu).mp le_rfl
    have := ncard_sdiff_add_ncard_of_subset d
    obtain ⟨B,b,c⟩ := exists_subset_card_eq (show t ≤ (A \ D).ncard by omega)
    exact ⟨B,b.trans sdiff_subset,c,fun j g ↦ ((hu j).monotone b).trans (h _ g)⟩
  rintro ⟨B,b,g,u'⟩
  have h := (amount_le (F := F) (S := S) hu).mpr
    (show ∃ D ⊆ A, D.ncard ≤ (A \ B).ncard ∧ ∀ j ∈ S, u j (A \ D) ≤ u j (F j)
      from ⟨_,sdiff_subset,le_rfl,by rwa [sdiff_sdiff_cancel_left b]⟩)
  have := ncard_sdiff_add_ncard_of_subset b
  omega

lemma demand (hu : ∀ i, StrictMono (u i)) (e : A.ncard < amount u F {i} A + B.ncard)
    (a : B ⊆ A) : u i (F i) < u i B := by
  by_contra! v
  exact e.not_ge ((amount_layer hu).mpr
    ⟨B,a,rfl,by simpa⟩)

end FairMany.Tariff
