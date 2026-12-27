module

public import LeanSmallProblems.FairLeafTight

/-! A block of simultaneous lower bounds ruling out every failure of the prescribed shapes. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T U : Set I}
  {A B : Set G} {k r b s h d : ℕ} {a : G}

variable {p : I → ℕ}
open Ceiling

variable [Fintype I] [Finite G]

/-- No rate hypothesis. The caps, the protected objective and the floors
are independent. The same incumbent rules out all dominated bursts. -/
theorem avoid_bursts (hu : ∀ j, StrictMono (u j)) (a : attainable u F)
    (e : ∀ j, u j ∅ < u j (F j)) (t : ∀ j ∈ S, 0 < p j)
    (b : ∀ j ∈ S, Enough u F j (k + 1)) (c : ∑ j, p j ≤ k)
    (m : ∀ j ∈ S, Nat.card I + k + ∑ l, p l ≤ Nat.card G + p j) :
    ∃ W, Feasible W ∧ Meets u F W ∧
      ∀ X, (∀ j ∈ S, u j (W j) ≤ u j (X j)) → ∀ i, ¬ Burst u F p S X k i := by
  classical
  have ne {Y : I → Set G} (v : Meets u F Y) (j) : (Y j).Nonempty := by
    by_contra! z
    have := (e j).trans_le (v j)
    rw [z] at this
    exact (lt_irrefl _) this
  by_contra! bad
  obtain ⟨Y,f,v⟩ := a
  obtain ⟨A,_,q,x⟩ := bad Y f v
  have d : Board u F p {q} A := ⟨x.good,x.base,x.fit⟩
  obtain ⟨U,y⟩ := d.best S
  obtain ⟨V,g,i,w⟩ := bad U y.good y.base
  obtain ⟨Z,z⟩ := y.restore hu w (ne y.base) c (m q x.owner)
    (b q x.owner) (fun j r ↦ g j r.1)
  obtain ⟨W,d⟩ := z.best S
  obtain ⟨X,h,j,r⟩ := bad W d.good d.base
  have l := Finset.single_le_sum (f := p) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)
  have := m q x.owner
  exact d.forbid hu r h c (ne d.base) (fun _ ↦ d.tight hu (by omega)) t

end FairMany.Retain
