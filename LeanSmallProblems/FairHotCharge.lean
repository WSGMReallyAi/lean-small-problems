module

public import LeanSmallProblems.FairLeafFinal

/-! Marked singletons and ordinary blocks cost the same. -/
@[expose] public section
namespace FairMany.Hot
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}

noncomputable def cost (b : ℕ) (U A : Set G) := A.ncard + b * (A ∩ U).ncard

def Unit (b : ℕ) (U A : Set G) := cost b U A = b + 1

def Plain (b : ℕ) (U A : Set G) := A.ncard = b + 1 ∧ Disjoint A U

/-- Only jointly attainable payments are charged. -/
def Toll (u : I → Set G → R) (F : I → Set G) (b : ℕ) (U : Set G) :=
  ∀ X, Feasible X → Meets u F X → ∀ j, b + 1 ≤ cost b U (X j)

variable [Finite G]

omit [Finite G] in
lemma cost_free (g : Disjoint A U) : cost b U A = A.ncard := by
  simp [cost,g.inter_eq]

omit [Finite G] in
lemma cost_ge (b : ℕ) (U A : Set G) : A.ncard ≤ cost b U A := Nat.le_add_right _ _

lemma cost_hit (g : (A ∩ U).Nonempty) : A.ncard + b ≤ cost b U A := by
  have h := (ncard_pos (by toFinite_tac)).mpr g
  exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left b h) _

lemma Unit.split (g : Unit b U A) : Plain b U A ∨ ∃ z ∈ U, A = {z} := by
  by_cases h : Disjoint A U
  · exact Or.inl ⟨(cost_free h).symm.trans g,h⟩
  obtain ⟨z,w,y⟩ := not_disjoint_iff.mp h
  have r := cost_hit (b := b) (A := A) (U := U) ⟨z,w,y⟩
  have a := (ncard_pos (by toFinite_tac)).mpr (show A.Nonempty from ⟨z,w⟩)
  unfold Unit at g
  obtain ⟨x,e⟩ := ncard_eq_one.mp (show A.ncard = 1 by omega)
  rw [e] at w
  exact Or.inr ⟨z,y,e.trans (congrArg singleton (mem_singleton_iff.mp w).symm)⟩

lemma Unit.single (g : Unit b U A) (z : a ∈ U) (p : a ∈ A) :
    A = {a} := by
  rcases g.split with h|⟨x,_,rfl⟩
  · exact (disjoint_left.mp h.2 p z).elim
  exact congrArg singleton (mem_singleton_iff.mp p).symm

omit [Finite G] in
lemma Plain.unit (g : Plain b U A) : Unit b U A := (cost_free g.2).trans g.1

lemma cost_disjoint (g : Disjoint A B) :
    cost b U (A ∪ B) = cost b U A + cost b U B := by
  have v : Disjoint (A ∩ U) (B ∩ U) := g.mono inter_subset_left inter_subset_left
  unfold cost
  rw [ncard_union_eq g,union_inter_distrib_right,ncard_union_eq v,mul_add]
  omega

end FairMany.Hot
