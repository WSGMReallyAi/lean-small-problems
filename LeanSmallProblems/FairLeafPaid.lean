module

public import LeanSmallProblems.FairLeafGuard
public import LeanSmallProblems.FairLatchPool

/-! Lower bounds valid only for simultaneous payments; actual claims satisfy them too. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T U : Set I}
  {A B : Set G} {k r b s h d : ℕ} {a : G}

variable {p : I → ℕ}
open Ceiling

/-- The inequalities are tested on feasible payments of all floors.
An unaffordable alternative cannot lower the price. -/
def Paid (u : I → Set G → R) (F : I → Set G) (p : I → ℕ) :=
  ∀ Y, Feasible Y → Meets u F Y → ∀ j, p j < (Y j).ncard

variable [Finite G]

lemma Paid.claim (c : Paid u F p) (hu : ∀ j, StrictMono (u j))
    (b : Enough u F i (k + 1)) (x : Feasible X) (m : Meets u F X)
    (d : Scale.Claim u X k j i A) : p j < A.ncard := by
  obtain ⟨h,Z,z,t,r,_,v,_⟩ := claim_pool hu x d
  have a (l) (e : l ≠ i) : u l (F l) ≤ u l (Z l) := (m l).trans (v l e)
  rw [← t]
  refine c Z z (fun l ↦ ?_) j
  by_cases e : l = i
  · subst l
    apply b.le hu ⟨Z,z,Subset.rfl,a⟩
    rw [r,h]
    have := c X x m j
    omega
  exact a l e

lemma some_claim (hu : ∀ j, StrictMono (u j)) (f : Fails u X k (X i)) :
    ∃ j A, Scale.Claim u X k j i A := by
  obtain ⟨s,e⟩ := Nat.exists_eq_add_of_le (fail_large hu f).le
  obtain ⟨A,a,h⟩ := exists_subset_card_eq (show s ≤ (X i).ncard by omega)
  obtain ⟨j,d⟩ := Space.strict f e a h
  exact ⟨j,A,d⟩

lemma panel_claim (hu : ∀ j, StrictMono (u j))
    (b : Enough u H i (k + 1)) (x : Panel u H S X)
    (g : ∀ j, (X j).Nonempty) (v : i ∉ S)
    (d : Scale.Claim u X k j i A) : j ∉ S := by
  intro s
  have := price hu x v s b d.sub d.want
  have := d.count
  have := (ncard_pos (by toFinite_tac)).mpr (g j)
  omega

end FairMany.Retain
