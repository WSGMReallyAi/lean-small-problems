module

public import LeanSmallProblems.FairLeafBoundary
public import LeanSmallProblems.FairLatchFinal

/-! A joint payment certificate via ordinary Hall tests on common choices of pools. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T U : Set I}
  {A B : Set G} {k r b s h d : ℕ} {a : G}

variable {p : I → ℕ}
open Ceiling

/-- A restriction on all simultaneous payments of the personal benchmarks. -/
def Billable (u : I → Set G → R) (k : ℕ) (p : I → ℕ) :=
  ∀ X, Feasible X → (∀ j, Pays (u j) k (X j)) → ∀ j, p j < (X j).ncard

/-- A single menu is fixed before testing all coalitions. -/
def HallBill (u : I → Set G → R) (k : ℕ) (p : I → ℕ) :=
  ∀ (d : I → ℕ) (P : I → Set G), Domain.Menu (fun j ↦ Pays (u j) k) ∅ P d →
    (∃ j, d j ≤ p j) → ∃ T : Finset I, (Access.area P T).ncard < ∑ j ∈ T, d j

variable [Finite I] [Finite G]

theorem hall_bill_iff : HallBill u k p ↔ Billable u k p := by
  let C j := Pays (u j) k
  constructor
  · intro h X x v j
    let d i := (X i).ncard
    obtain ⟨P,m,r⟩ := (Domain.cards C ∅ d).mp
      ⟨X,⟨x,empty_subset _,v⟩,fun _ ↦ rfl⟩
    by_contra! a
    obtain ⟨T,t⟩ := h d P m ⟨j,a⟩
    exact t.not_ge (r T)
  intro h d P m o
  by_contra! b
  obtain ⟨X,x,l⟩ := (Domain.cards C ∅ d).mpr ⟨P,m,b⟩
  obtain ⟨j,g⟩ := o
  exact (h X x.1 x.2.2 j).not_ge ((l j).le.trans g)

noncomputable def cheapestCost (u : I → Set G → R) (k : ℕ) (j : I) :=
  sInf {d : ℕ | ∃ X, Feasible X ∧ (∀ i, Pays (u i) k (X i)) ∧ (X j).ncard = d + 1}

omit [Finite I] in
theorem cheapest_cost (hu : ∀ j, StrictMono (u j)) :
    Billable u k (cheapestCost u k) := by
  intro X x m j
  have g := (ncard_pos (by toFinite_tac)).mpr (benchmark_ne hu (m j))
  have l : cheapestCost u k j ≤ (X j).ncard - 1 :=
    Nat.sInf_le ⟨X,x,m,by omega⟩
  omega

omit [Finite I] in
theorem cheapest_attained (hu : ∀ j, StrictMono (u j))
    (x : Feasible X) (m : ∀ i, Pays (u i) k (X i)) (j : I) :
    ∃ Y, Feasible Y ∧ (∀ i, Pays (u i) k (Y i)) ∧ (Y j).ncard = cheapestCost u k j + 1 := by
  have g := (ncard_pos (by toFinite_tac)).mpr (benchmark_ne hu (m j))
  exact Nat.sInf_mem (s := {d : ℕ | ∃ Y, Feasible Y ∧ (∀ i, Pays (u i) k (Y i)) ∧
    (Y j).ncard = d + 1}) ⟨(X j).ncard - 1,X,x,m,by omega⟩

end FairMany.Retain
