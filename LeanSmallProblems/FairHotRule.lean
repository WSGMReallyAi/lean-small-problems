module

public import LeanSmallProblems.FairHotSum

/-! Conditional ceilings and marked prices paid simultaneously on a common floor. -/
@[expose] public section
namespace FairMany.Hot
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}

structure Rule (u : I → Set G → R) (F : I → Set G) (U : Set G) (k b : ℕ) : Prop where
  base : Base u (fun _ ↦ k + 1) F
  toll : Toll u F b U
  pos : 0 < k
  mark : 0 < b
  bound : supply b U ≤ Nat.card I * (b + 1) + k

structure Row (u : I → Set G → R) (F X : I → Set G) (U : Set G)
    (k b : ℕ) (i : I) : Prop where
  part : Partitioned X
  pay : Meets u F X
  fail : Fails u X k (X i)
  normal : ∀ j, j ≠ i → Unit b U (X j)
  size : (X i).ncard = k + (b + 1)
  cold : Disjoint (X i) U

lemma Rule.ne (r : Rule u F U k b) (m : Meets u F X) (j : I) : (X j).Nonempty :=
  Axis.positive r.base.pos m j

lemma Row.single [Finite G] (x : Row u F X U k b i) (t : a ∈ U) (s : a ∈ X j) :
    j ≠ i ∧ X j = {a} := by
  have n : j ≠ i := fun e ↦ disjoint_left.mp x.cold (e ▸ s) t
  exact ⟨n,(x.normal _ n).single t s⟩

variable [Finite G]

lemma Rule.due (r : Rule u F U k b) (hu : ∀ j, StrictMono (u j))
    (x : Feasible X) (m : Meets u F X) (d : Scale.Claim u X k q i A) :
    b + 1 ≤ cost b U A := by
  obtain ⟨c,Z,z,t,v,_,l,_⟩ := claim_pool hu x d
  have a (j) (e : j ≠ i) : u j (F j) ≤ u j (Z j) := (m j).trans (l j e)
  rw [← t]
  refine r.toll Z z (fun j ↦ ?_) q
  by_cases e : j = i
  · subst j
    apply (r.base.cap i).le hu ⟨Z,z,Subset.rfl,a⟩
    rw [v,c]
    have := (ncard_pos (by toFinite_tac)).mpr (r.ne m q)
    omega
  exact a j e

lemma Rule.removal (r : Rule u F U k b) (hu : ∀ j, StrictMono (u j))
    (x : Feasible X) (m : Meets u F X) (f : Fails u X k (X i))
    (a : A ⊆ X i) (d : A.ncard = k) : b + 1 + cost b U A ≤ cost b U (X i) := by
  have := ncard_sdiff_add_ncard_of_subset a
  obtain ⟨q,g⟩ := Space.strict f
    (show (X i).ncard = k + (X i \ A).ncard by omega) sdiff_subset rfl
  have l := r.due hu x m g
  have e := cost_disjoint (b := b) (U := U)
    (show Disjoint (X i \ A) A from disjoint_left.mpr fun _ h ↦ h.2)
  rw [sdiff_union_of_subset a] at e
  omega

end FairMany.Hot
