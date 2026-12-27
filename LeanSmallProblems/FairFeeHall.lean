module

public import LeanSmallProblems.FairFeeTest

/-! An exact Hall test for simultaneous affordability at specified personal rates. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

variable [Fintype G]

/-- The same pools must serve all groups. A witness of underpayment
is one named recipient, chosen before the menu of pools is fixed. -/
def Hall (u : I → Set G → R) (k : ℕ) (p : I → ℕ) (w : G → ℕ) :=
  ∀ (i : I) (d : I → ℕ) (P : I → Set G),
    Domain.Menu (fun j A ↦ Pays (u j) k A ∧ (j = i → value k w A < p j)) ∅ P d →
    ∃ T : Finset I, (Access.area P T).ncard < ∑ j ∈ T, d j

theorem hall_iff [Finite I] : Hall u k p w ↔ Joint u k p w := by
  constructor
  · intro h X x g i
    by_contra! a
    let C j A := Pays (u j) k A ∧ (j = i → value k w A < p j)
    have t : Domain.Witness C ∅ X :=
      ⟨x,empty_subset _,fun j ↦ ⟨g j,fun e ↦ by subst j; exact a⟩⟩
    obtain ⟨P,m,r⟩ := (Domain.cards C ∅ (fun j ↦ (X j).ncard)).mp ⟨X,t,fun _ ↦ rfl⟩
    obtain ⟨T,e⟩ := h i _ P m
    exact e.not_ge (r T)
  intro h i d P m
  by_contra! b
  obtain ⟨X,x,_⟩ := (Domain.cards _ _ d).mpr ⟨P,m,b⟩
  exact ((x.2.2 i).2 rfl).not_ge (h X x.1 (fun j ↦ (x.2.2 j).1) i)

noncomputable def rate (u : I → Set G → R) (k : ℕ) (w : G → ℕ) (i : I) :=
  sInf {d : ℕ | ∃ X, Feasible X ∧ (∀ j, Pays (u j) k (X j)) ∧ value k w (X i) = d}

lemma joint_rate (u : I → Set G → R) (k : ℕ) (w : G → ℕ) : Joint u k (rate u k w) w :=
  fun X x g _ ↦ Nat.sInf_le ⟨X,x,g,rfl⟩

lemma greatest (x : Feasible X) (m : ∀ j, Pays (u j) k (X j)) :
    Joint u k p w ↔ p ≤ rate u k w := by
  constructor
  · intro c i
    obtain ⟨Y,y,g,h⟩ := Nat.sInf_mem
      (s := {d : ℕ | ∃ Y, Feasible Y ∧ (∀ j, Pays (u j) k (Y j)) ∧ value k w (Y i) = d})
      ⟨_,X,x,m,rfl⟩
    exact (c _ y g i).trans h.le
  exact fun h Y y g i ↦ (h i).trans (joint_rate u k w Y y g i)

end FairMany.Fee
