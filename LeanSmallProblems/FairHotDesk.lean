module

public import LeanSmallProblems.FairHotShape

/-! Interim allocations with exact bundle costs except at prescribed agents. -/
@[expose] public section
namespace FairMany.Hot
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}

structure Desk (u : I → Set G → R) (F : I → Set G) (U : Set G)
    (b : ℕ) (T : Set I) (W : I → Set G) : Prop where
  good : Feasible W
  pay : Meets u F W
  fit : ∀ j ∉ T, Unit b U (W j)

structure Opt (u : I → Set G → R) (F : I → Set G) (U : Set G)
    (b : ℕ) (T : Set I) (W : I → Set G) : Prop extends Desk u F U b T W where
  top : ∀ Y, Desk u F U b T Y → (∀ j ∉ T, u j (W j) ≤ u j (Y j)) →
    ∀ j ∉ T, u j (Y j) ≤ u j (W j)

theorem Desk.opt [Finite I] [Finite G] (w : Desk u F U b T W) :
    ∃ Y, Opt u F U b T Y := by
  let v (X : I → Set G) (j : ↥Tᶜ) := u j (X j)
  obtain ⟨Y,y,h⟩ := Set.Finite.exists_maximalFor v {Y | Desk u F U b T Y}
    (by toFinite_tac) ⟨W,w⟩
  exact ⟨Y,y,fun Z z g j e ↦ h (j := Z) z (fun l ↦ g l l.property) ⟨j,e⟩⟩

lemma Opt.raise (w : Opt u F U b T W) (y : Desk u F U b T Y)
    (g : Meets u W Y) : Opt u F U b T Y :=
  ⟨y,fun Z z l j d ↦ (w.top Z z (fun i a ↦ (g i).trans (l i a)) j d).trans (g j)⟩

/-- The listed people are left empty. Everyone else has unit cost. -/
structure Blank (u : I → Set G → R) (F W X Y : I → Set G) (U : Set G)
    (b : ℕ) (T : Set I) : Prop where
  good : Feasible Y
  zero : ∀ j ∈ T, Y j = ∅
  mix : ∀ j ∉ T, Y j = W j ∨ Y j = X j
  fit : ∀ j ∉ T, Unit b U (Y j)
  pay : ∀ j ∉ T, u j (F j) ≤ u j (Y j)
  keep : Disjoint (Free Y) U

lemma Blank.finish (y : Blank u F W X Y U b ∅) : Desk u F U b ∅ Y :=
  ⟨y.good,fun j ↦ y.pay j (notMem_empty _),y.fit⟩

lemma Blank.stay (y : Blank u F W X Y U b T) (g : Meets u W X)
    (d : j ∉ T) : u j (W j) ≤ u j (Y j) := by
  rcases y.mix j d with h|h
  · rw [h]
  rw [h]; exact g j

end FairMany.Hot
