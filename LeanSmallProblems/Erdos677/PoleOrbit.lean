module

public import Mathlib

/-!
# 任意一族线性算子的逐次张成与首次非零读数
-/

@[expose] public section
namespace Erdos677.PoleOrbit
open Module
noncomputable section

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    {A : ι → V →ₗ[K] V} {v : V} {S : Submodule K V} {q i : ℕ}

def steps (A : ι → V →ₗ[K] V) (v : V) : ℕ → Submodule K V
  | 0 => K ∙ v
  | n + 1 => steps A v n ⊔ ⨆ j, (steps A v n).map (A j)

lemma grow (A : ι → V →ₗ[K] V) (v : V) : Monotone (steps A v) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [steps]
  exact le_sup_left

lemma stable (h : steps A v i = steps A v (i + 1)) (t : ℕ) :
    steps A v (i + t) = steps A v i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← Nat.add_assoc]
    simp only [steps, ih]
    exact h.symm

lemma strict (h : steps A v i ≤ S) (he : ∃ t, ¬ steps A v t ≤ S) :
    steps A v i < steps A v (i + 1) := by
  refine lt_of_le_of_ne (grow A v (Nat.le_succ i)) (fun eq => ?_)
  obtain ⟨t,ht⟩ := he
  exact ht ((grow A v (Nat.le_add_left t i)).trans ((stable eq t).le.trans h))

variable [FiniteDimensional K V]

/-- 在读数恒零的前 q 层中，每再走一步，维数至少增加一。 -/
theorem tail (hs : ∀ j < q, steps A v j ≤ S) (he : ∃ t, ¬ steps A v t ≤ S)
    (i : ℕ) : finrank K (steps A v i) + (q - i) ≤ finrank K V := by
  have aux (t : ℕ) (h : i + t ≤ q) :
      finrank K (steps A v i) + t ≤ finrank K (steps A v (i + t)) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hlt := Submodule.finrank_lt_finrank_of_lt
        (strict (hs (i + t) (by omega)) he)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) hlt)
  by_cases hi : i ≤ q
  · exact (aux (q - i) (by omega)).trans (Submodule.finrank_le _)
  simpa [Nat.sub_eq_zero_of_le (le_of_not_ge hi)] using
    (Submodule.finrank_le (steps A v i))

theorem gap (hv : v ≠ 0) (hs : ∀ j < q, steps A v j ≤ S)
    (he : ∃ t, ¬ steps A v t ≤ S) : q + 1 ≤ finrank K V := by
  have h := tail hs he 0
  rw [steps,finrank_span_singleton (K := K) hv] at h
  omega

/-- 低阶单项式的个数过多时，必有非零组合在轨道上消失。 -/
theorem relation {J : Type*} [Fintype J] (hs : ∀ j < q, steps A v j ≤ S)
    (he : ∃ t, ¬ steps A v t ≤ S) (f : J → V)
    (hf : ∀ j, f j ∈ steps A v i)
    (hc : finrank K V < Fintype.card J + (q - i)) :
    ∃ c : J → K, (∑ j, c j • f j) = 0 ∧ ∃ j, c j ≠ 0 := by
  let g : J → steps A v i := fun j => ⟨f j,hf j⟩
  have hn : ¬ LinearIndependent K g := by
    intro hl
    have h := hl.fintype_card_le_finrank
    have := tail hs he i
    omega
  obtain ⟨c,hc₁,hc₂⟩ := Fintype.not_linearIndependent_iff.mp hn
  refine ⟨c,?_,hc₂⟩
  simpa [g] using congrArg (fun x : steps A v i => (x : V)) hc₁

end
end Erdos677.PoleOrbit
