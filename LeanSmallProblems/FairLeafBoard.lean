module

public import LeanSmallProblems.FairLeafExchange
public import LeanSmallProblems.FairCeilingPrice
public import LeanSmallProblems.FairDomainHall

/-! Pareto maxima with personal size ceilings and a chosen set of exemptions. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T U : Set I}
  {A B : Set G} {k r b s h d : ℕ} {a : G}

variable {p : I → ℕ}

/-- Prices are measured above a singleton. Outside T the ceiling is binding. -/
structure Board (u : I → Set G → R) (F : I → Set G) (p : I → ℕ)
    (T : Set I) (W : I → Set G) : Prop where
  good : Feasible W
  base : Meets u F W
  size : ∀ j ∉ T, (W j).ncard ≤ p j + 1

structure Best (u : I → Set G → R) (F : I → Set G) (p : I → ℕ)
    (S T : Set I) (W : I → Set G) : Prop extends Board u F p T W where
  top : ∀ Y, Board u F p T Y → (∀ j ∈ S \ T, u j (W j) ≤ u j (Y j)) →
    ∀ j ∈ S \ T, u j (Y j) ≤ u j (W j)

theorem Board.best [Finite I] [Finite G] (g : Board u F p T W) (S : Set I) :
    ∃ Y, Best u F p S T Y := by
  let vec (Y : I → Set G) (j : ↥(S \ T)) := u j (Y j)
  obtain ⟨Y,b,h⟩ := Set.Finite.exists_maximalFor vec
    {Y | Board u F p T Y} (by toFinite_tac) ⟨W,g⟩
  exact ⟨Y,b,fun Z z v i e ↦ h (j := Z) z (fun j ↦ v j j.property) ⟨i,e⟩⟩

/-- A failure with all remaining bundles within their ceilings. -/
structure Burst (u : I → Set G → R) (F : I → Set G) (p : I → ℕ)
    (S : Set I) (X : I → Set G) (k : ℕ) (i : I) : Prop where
  good : Feasible X
  base : Meets u F X
  fail : Fails u X k (X i)
  owner : i ∈ S
  fit : ∀ j, j ≠ i → (X j).ncard ≤ p j + 1
  claim : ∀ j A, Scale.Claim u X k j i A → j ∈ S ∧ A.ncard ≤ p j + 1

end FairMany.Retain
