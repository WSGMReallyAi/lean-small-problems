module

public import LeanSmallProblems.FairFeePriority

/-! Exact costs outside the exceptional group and priority optimization. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

variable {bill : I → ℕ} {tax : G → ℕ}
variable [Fintype G]

structure Desk (u : I → Set G → R) (F : I → Set G) (bill : I → ℕ) (tax : G → ℕ)
    (T : Set I) (W : I → Set G) : Prop where
  good : Feasible W
  pay : Meets u F W
  fit : ∀ j ∉ T, Rate tax (bill j) (W j)

structure Opt (u : I → Set G → R) (F : I → Set G) (bill : I → ℕ) (tax : G → ℕ)
    (T : Set I) (W : I → Set G) : Prop extends Desk u F bill tax T W where
  top : ∀ Y, Desk u F bill tax T Y → (∀ j ∉ T, obj u F bill j (W j) ≤ obj u F bill j (Y j)) →
    ∀ j ∉ T, obj u F bill j (Y j) ≤ obj u F bill j (W j)

theorem Desk.opt [Finite I] (w : Desk u F bill tax T W) :
    ∃ Y, Opt u F bill tax T Y := by
  let v (X : I → Set G) (j : ↥Tᶜ) := obj u F bill j (X j)
  obtain ⟨Y,y,h⟩ := Set.Finite.exists_maximalFor v {Y | Desk u F bill tax T Y}
    (by toFinite_tac) ⟨W,w⟩
  exact ⟨Y,y,fun Z z g j e ↦ h (j := Z) z (fun l ↦ g l l.property) ⟨j,e⟩⟩

lemma Opt.raise (w : Opt u F bill tax T W) (y : Desk u F bill tax T Y)
    (g : Meets (obj u F bill) W Y) : Opt u F bill tax T Y :=
  ⟨y,fun Z z l j d ↦ (w.top Z z (fun i a ↦ (g i).trans (l i a)) j d).trans (g j)⟩

/-- The listed people are left empty. Everyone else pays the individual rate. -/
structure Blank (u : I → Set G → R) (F W X Y : I → Set G) (bill : I → ℕ) (tax : G → ℕ)
    (T : Set I) : Prop where
  good : Feasible Y
  zero : ∀ j ∈ T, Y j = ∅
  mix : ∀ j ∉ T, Y j = W j ∨ Y j = X j
  fit : ∀ j ∉ T, Rate tax (bill j) (Y j)
  pay : ∀ j ∉ T, u j (F j) ≤ u j (Y j)
  keep : Disjoint (Free Y) (marked tax)

lemma Blank.finish (y : Blank u F W X Y bill tax ∅) : Desk u F bill tax ∅ Y :=
  ⟨y.good,fun j ↦ y.pay j (notMem_empty _),y.fit⟩

lemma Blank.stay (y : Blank u F W X Y bill tax T) (g : Meets (obj u F bill) W X)
    (d : j ∉ T) : obj u F bill j (W j) ≤ obj u F bill j (Y j) := by
  rcases y.mix j d with h|h
  · rw [h]
  rw [h]; exact g j

end FairMany.Fee
