module

public import LeanSmallProblems.FairPlateauCover

/-! If both directions have more obstructing items than their
respective budgets, the two rows split along a common set of goods.
No utilities or demand assumptions are needed for this split. -/
@[expose] public section
namespace FairMany.Plateau
open Set Growing Front Scarf

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {L M k b d r t : ℕ} {v w : I → ℕ} {K : I → ℕ}

open Retain
variable {P V : I → Set G} {D E : Set I}

open Swap
variable {e f s : ℕ} {p : I}

lemma closed_items (x : Partitioned X) (c : Retain.Closed W X ∅ D) :
    Items W D ⊆ Items X D := by
  rintro z ⟨j,r,t⟩
  obtain ⟨i,h⟩ := x.2 z
  exact ⟨i,c j r i (notMem_empty _) ⟨z,t,h⟩,h⟩

lemma reverse_closed (c : Retain.Closed W X ∅ D) :
    Retain.Closed X W ∅ Dᶜ := by
  rintro j d i _ ⟨z,t,h⟩ r
  exact d (c i r j (notMem_empty _) ⟨z,h,t⟩)

lemma closed_of_unreachable (n : i ≠ j) (v : j ∉ Path W X i ∅) :
    Retain.Closed W X ∅ (Path W X i {j}) := by
  rintro l d r _ ⟨z,h,t⟩
  by_cases a : r = j
  · exact (v ((path_last n).mpr ⟨z,⟨l,d,h⟩,by rwa [← a]⟩)).elim
  exact force_closed _ d _ a ⟨z,h,t⟩

variable [Finite I] [Finite G]

theorem large_gate (w : Feasible W) (x : Feasible X)
    (v : ∀ l, (W l).Nonempty) (n : i ≠ j)
    (m : Nat.card G ≤ Nat.card I + k + b) (r : b < (W j).ncard)
    (h : k < (Gate W X i {j}).ncard) :
    Nat.card G = Nat.card I + k + b ∧ (W j).ncard = b + 1 ∧
    (Gate W X i {j}).ncard = k + 1 ∧
    Retain.Closed W X ∅ (Path W X i {j}) ∧
    (∀ l ∉ Path W X i {j}, l ≠ j → (W l).ncard = 1) ∧
    Excess W (Path W X i {j}) = k := by
  let D := Path W X i {j}
  have p : i ∉ ({j} : Set I) := n
  have t : j ∈ Dᶜ := disjoint_singleton_right.mp (path_cut p)
  have c := gate_count w x v p
  have u := excess_at w v t
  have a := Domain.stock_count w D
  have := ncard_add_ncard_compl D
  have := excess_eq w v D
  have := excess_eq w v Dᶜ
  change (Gate W X i {j}).ncard + _ + _ + Excess W Dᶜ + _ = _ at c
  refine ⟨by omega,by omega,by omega,closed_of_unreachable n ?_,?_,?_⟩
  · intro y
    have := path_gate w x v n y
    omega
  · intro l g z
    exact (excess_zero (D := Dᶜ \ {j}) w v).mp (by omega) l ⟨g,z⟩
  change Excess W D = k
  omega

end FairMany.Plateau
