module

public import LeanSmallProblems.TopKVoting.Clones

/-! # One missing name leaves the full randomized problem unchanged -/

@[expose] public section
noncomputable section

namespace TopKVoting.LastReport
open Paper Ballots Mixed Variable

variable {k : ℕ}

theorem finishList (b : Report k (k + 1)) :
    ∃ c : Report (k + 1) (k + 1), ∀ a e, Above c a e → Above b a e := by
  have hn : ¬ Function.Surjective b := by
    intro h
    have := Fintype.card_le_of_surjective b h
    simp at this
  obtain ⟨o,ho⟩ := not_forall.mp hn
  let f : Fin (k + 1) → Fin (k + 1) := Fin.lastCases o b
  have hf : Function.Injective f := by
    intro i j he
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · rfl
    · simp only [f,Fin.lastCases_last,Fin.lastCases_castSucc] at he
      exact (ho ⟨_,he.symm⟩).elim
    · simp only [f,Fin.lastCases_last,Fin.lastCases_castSucc] at he
      exact (ho ⟨_,he⟩).elim
    · simp only [f,Fin.lastCases_castSucc] at he
      exact congrArg Fin.castSucc (b.injective he)
  let c : Report (k + 1) (k + 1) := ⟨f,hf⟩
  refine ⟨c,?_⟩
  rintro a e ⟨i,rfl,he⟩
  obtain ⟨j,rfl,hij⟩ := he.resolve_right (not_not.mpr (Finite.surjective_of_injective hf e))
  cases i using Fin.lastCases with
  | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
  | cast i =>
    refine ⟨i,by simp [c,f],?_⟩
    cases j using Fin.lastCases with
    | last => exact Or.inr (by simpa [c,f] using ho)
    | cast j => exact Or.inl ⟨j,by simp [c,f],by simpa using hij⟩

theorem optimal_eq (hk : 1 ≤ k) : optimal k (k + 1) = optimal (k + 1) (k + 1) := by
  apply le_antisymm
  · obtain ⟨hd,h⟩ := (attained (by omega : 1 ≤ k + 1) le_rfl).1
    apply (attained hk (Nat.le_succ k)).2
    refine ⟨hd,fun σ => ?_⟩
    choose c hc using fun i => finishList (σ.report i)
    let τ : Profile (k + 1) (k + 1) := { voters := σ.voters, report := c }
    obtain ⟨p,hp,hs⟩ := h τ
    refine ⟨p,hp,?_⟩
    intro Y inst v u he o
    exact hs Y v u (fun i a e h' => he i a e (hc i a e h')) o
  simpa using Clones.optimal_le (n := k + 1) (k := k + 1) (l := k) (r := 1)
    (by omega) le_rfl hk (by omega)

theorem four : optimal 3 4 = optimal 4 4 := optimal_eq (by decide)

end TopKVoting.LastReport
