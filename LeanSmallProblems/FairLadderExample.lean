module

public import LeanSmallProblems.FairLadderTest

/-! A concrete family where both direct strict comparisons with
singletons fail. The number of goods has no upper bound. -/
@[expose] public section
namespace FairMany.Ladder
open Set Ceiling

variable {I G : Type*} {k s : ℕ} {C B A : Set G}

open scoped Classical in
noncomputable def bonus (k : ℕ) (C A : Set G) : ℕ :=
  A.ncard + if A ⊆ C then 0 else k

lemma bonus_low (h : A ⊆ C) : bonus k C A = A.ncard := by simp [bonus,h]
lemma bonus_high (h : ¬ A ⊆ C) : bonus k C A = A.ncard + k := by simp [bonus,h]
lemma bonus_cap (k : ℕ) (C A : Set G) :
    A.ncard ≤ bonus k C A ∧ bonus k C A ≤ A.ncard + k := by
  unfold bonus
  split <;> omega

variable [Finite G]

theorem bonus_strict (k : ℕ) (C : Set G) : StrictMono (bonus k C) := by
  intro A B h
  have := ncard_lt_ncard h
  by_cases e : B ⊆ C
  · rw [bonus_low e,bonus_low (h.1.trans e)]
    exact this
  rw [bonus_high e]
  have := bonus_cap k C A
  omega

theorem bonus_quota (hk : 2 ≤ k) (c : C.ncard ≤ k + 1) (e : 1 ≤ s) :
    Quota (bonus k C) (k + s) (s + 1) := by
  refine ⟨by omega,?_⟩
  intro A B a b
  obtain ⟨y,h,g⟩ := not_subset.mp (show ¬ B ⊆ C from fun t ↦ by
    have := ncard_le_ncard t; omega)
  have v := ncard_sdiff_singleton_of_mem h
  obtain ⟨x,d,w⟩ := (ncard_pos (s := B \ {y}) (by toFinite_tac)).mp (by omega)
  have n : ¬ B \ {x} ⊆ C := fun p ↦ g (p ⟨h,fun z ↦ w (mem_singleton_iff.mpr
    (mem_singleton_iff.mp z).symm)⟩)
  refine ⟨x,d,?_⟩
  rw [bonus_high n,ncard_sdiff_singleton_of_mem d]
  have := bonus_cap k C A
  omega

theorem bonus_all [Finite I] [Nonempty I] (hk : 2 ≤ k) {D : I → Set G}
    (c : ∀ i, (D i).ncard ≤ k + 1) : Solution (fun i ↦ bonus k (D i)) k := by
  apply unlimited (fun i ↦ bonus_strict k (D i)) (by omega)
  · intro i z A a
    have b := (bonus_cap k (D i) {z}).2
    rw [ncard_singleton] at b
    exact b.trans ((show 1 + k ≤ A.ncard by omega).trans (bonus_cap _ _ _).1)
  exact fun _ e i ↦ bonus_quota hk (c i) e

theorem bonus_tie {x : G} (c : C.ncard = k + 1) (z : x ∉ C) :
    bonus k C {x} = bonus k C C ∧ ¬ Quota (bonus k C) k 1 ∧
    ∀ D ⊂ C, bonus k C D < bonus k C {x} := by
  have a : bonus k C {x} = k + 1 := by
    rw [bonus_high (by simpa using z),ncard_singleton,Nat.add_comm]
  have v (D : Set G) (d : D ⊂ C) : bonus k C D < bonus k C {x} := by
    rw [bonus_low d.1,a,← c]
    exact ncard_lt_ncard d
  refine ⟨by rw [bonus_low Subset.rfl,c,a],?_,v⟩
  intro q
  obtain ⟨y,b,l⟩ := q.2 {x} C (ncard_singleton _) c
  exact l.not_ge (v _ ⟨sdiff_subset,fun e ↦ (e b).2 rfl⟩).le

end FairMany.Ladder
