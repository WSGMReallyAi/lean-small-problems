module

public import LeanSmallProblems.FairHotFinal

/-! Separate nonnegative integer prices on agents and individual goods. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

def marked (w : G → ℕ) := {a | 0 < w a}

variable [Fintype G]

open Classical in
noncomputable def extra (w : G → ℕ) (A : Set G) := ∑ a ∈ A.toFinset, w a

noncomputable def cost (w : G → ℕ) (A : Set G) := A.ncard + extra w A

lemma plain (g : Disjoint A (marked w)) : cost w A = A.ncard := by
  classical
  have z : extra w A = 0 := by
    unfold extra
    refine Finset.sum_eq_zero fun a t ↦ Nat.eq_zero_of_not_pos ?_
    exact disjoint_left.mp g (mem_toFinset.mp t)
  simp [cost,z]

lemma item (t : a ∈ A) : w a ≤ extra w A := by
  classical
  exact Finset.single_le_sum (f := w) (fun _ _ ↦ Nat.zero_le _) (mem_toFinset.mpr t)

lemma unmarked (g : cost w A ≤ A.ncard) : Disjoint A (marked w) := by
  rw [disjoint_left]
  intro z t d
  change 0 < w z at d
  have := item (w := w) t
  unfold cost at g
  omega

@[simp] lemma one (a : G) (w : G → ℕ) : cost w {a} = 1 + w a := by
  classical
  simp [cost,extra]

lemma add (g : Disjoint A B) : cost w (A ∪ B) = cost w A + cost w B := by
  classical
  have e : Disjoint A.toFinset B.toFinset :=
    Finset.disjoint_left.mpr fun _ a b ↦ disjoint_left.mp g (mem_toFinset.mp a) (mem_toFinset.mp b)
  unfold cost extra
  rw [ncard_union_eq g,toFinset_union,Finset.sum_union e]
  omega

lemma super_extra (w : G → ℕ) : Super (extra w) := by
  intro A B d
  have h := add (w := w) d
  unfold cost at h
  rw [ncard_union_eq d] at h
  omega

open Classical in
lemma cost_eq (w : G → ℕ) (A : Set G) :
    cost w A = ∑ a ∈ A.toFinset, (1 + w a) := by
  classical
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,← ncard_eq_toFinset_card']
  rfl

end FairMany.Fee
