module

public import LeanSmallProblems.FairFeeRate

/-! Individual charges imposed only on packages in simultaneous feasible assignments. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

variable [Fintype I] [Fintype G]

structure Rule (u : I → Set G → R) (F : I → Set G) (p : I → ℕ) (w : G → ℕ)
    (k : ℕ) : Prop where
  base : Base u (fun _ ↦ k + 1) F
  law : ∀ X, Feasible X → Meets u F X → ∀ i, Pay w (p i) (X i)
  high : ∀ X, Feasible X → Meets u F X → ∀ i, (X i).ncard = k + 1 →
    X i ⊆ marked w → p i < extra w (X i)
  pos : 0 < k
  bound : Nat.card G + ∑ a, w a ≤ Nat.card I + ∑ j, p j + k

structure Row (u : I → Set G → R) (F X : I → Set G) (p : I → ℕ) (w : G → ℕ)
    (k : ℕ) (i : I) : Prop where
  part : Partitioned X
  pay : Meets u F X
  fail : Fails u X k (X i)
  low : i ∈ Cheapest p
  normal : ∀ j, j ≠ i → Rate w (p j) (X j)
  size : (X i).ncard = k + (p i + 1)
  cold : Disjoint (X i) (marked w)
  cheap : ∀ ⦃q A⦄, Scale.Claim u X k q i A → q ∈ Cheapest p

lemma Rule.ne (r : Rule u F p w k) (m : Meets u F X) (j : I) : (X j).Nonempty :=
  Axis.positive r.base.pos m j

omit [Fintype I] in
lemma Row.single (x : Row u F X p w k i) (t : a ∈ marked w) (s : a ∈ X j) :
    j ≠ i ∧ X j = {a} := by
  have n : j ≠ i := fun e ↦ disjoint_left.mp x.cold (e ▸ s) t
  exact ⟨n,(x.normal _ n).single _ t s⟩

lemma Rule.due (r : Rule u F p w k) (hu : ∀ j, StrictMono (u j))
    (x : Feasible X) (m : Meets u F X) (d : Scale.Claim u X k q i A) :
    Pay w (p q) A := by
  obtain ⟨c,Z,z,t,v,_,l,_⟩ := claim_pool hu x d
  have a (j) (e : j ≠ i) : u j (F j) ≤ u j (Z j) := (m j).trans (l j e)
  rw [← t]
  refine r.law Z z (fun j ↦ ?_) q
  by_cases e : j = i
  · subst j
    apply (r.base.cap i).le hu ⟨Z,z,Subset.rfl,a⟩
    rw [v,c]
    have := (ncard_pos (by toFinite_tac)).mpr (r.ne m q)
    omega
  exact a j e

end FairMany.Fee
