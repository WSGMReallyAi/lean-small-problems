module

public import LeanSmallProblems.FairLeafBoard

/-! No joint claim can get around a Pareto maximum under the same ceilings. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T U : Set I}
  {A B : Set G} {k r b s h d : ℕ} {a : G}

variable {p : I → ℕ}
open Ceiling

lemma Best.block (v : Best u F p S ∅ W) (a : Burst u F p S X k i)
    (g : ∀ j ∈ S, u j (W j) ≤ u j (X j)) : ¬ Jointly u W X k i := by
  intro e
  obtain ⟨Y,y,o,c,q,z⟩ := e.replace
  have t : Board u F p ∅ Y := by
    refine ⟨y,fun j ↦ ?_,fun j _ ↦ ?_⟩
    · rcases c j with l|l|l
      · rw [l]; exact v.base j
      · rw [l]; exact a.base j
      exact (a.base j).trans l.want.le
    by_cases d : j = i
    · rw [d,o]; exact v.size i (notMem_empty _)
    rcases c j with l|l|l
    · rw [l]; exact v.size j (notMem_empty _)
    · rw [l]; exact a.fit _ d
    exact (a.claim _ _ l).2
  have h (j) (s : j ∈ S \ (∅ : Set I)) : u j (W j) ≤ u j (Y j) := by
    rcases c j with l|l|l
    · rw [l]
    · rw [l]; exact g j s.1
    exact (g j s.1).trans l.want.le
  have d := (a.claim _ _ z).1
  exact ((g q d).trans_lt z.want).not_ge (v.top Y t h q ⟨d,notMem_empty _⟩)

variable [Fintype I] [Finite G]

lemma Board.use (v : Board u F p ∅ W) (c : ∑ j, p j ≤ k) :
    Nat.card G ≤ Nat.card I + k + (Free W).ncard := by
  have h : ∑ j, (W j).ncard ≤ ∑ j, (p j + 1) :=
    Finset.sum_le_sum fun j _ ↦ v.size j (notMem_empty _)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at h
  have := Domain.total v.good
  have : Nat.card I = Fintype.card I := Nat.card_eq_fintype_card
  omega

theorem Best.forbid (v : Best u F p S ∅ W) (hu : ∀ j, StrictMono (u j))
    (a : Burst u F p S X k i) (g : ∀ j ∈ S, u j (W j) ≤ u j (X j))
    (c : ∑ j, p j ≤ k) (h : ∀ j, (W j).Nonempty) (l : ∀ j ∈ S, p j < (W j).ncard)
    (t : ∀ j ∈ S, 0 < p j) : False := by
  obtain ⟨s,e⟩ := Nat.exists_eq_add_of_le (fail_large hu a.fail).le
  apply v.block a g
  apply jointly_count hu v.good a.good h a.fail e (v.toBoard.use c)
  rintro j ⟨A,z⟩
  obtain ⟨d,b⟩ := a.claim _ _ z
  have := z.count
  have := l j d
  have := t j d
  exact ⟨by omega,Or.inl (by omega)⟩

end FairMany.Retain
