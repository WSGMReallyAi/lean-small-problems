module

public import LeanSmallProblems.FairPoolOdd
public import LeanSmallProblems.FairPoolLarge

/-! One minimum for all deletion budgets and all positive observer counts. -/
@[expose] public section
namespace FairMany.PairBlock
open Set

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {C : Set G}
  [Finite G] [Finite I] [Nonempty I]

def exactPossible (g s k : ℕ) : Prop :=
  if s % 2 = 0 then s + 2 ≤ 2*g else s/2 + 1 ≤ 2*k*(g - (s/2 + 2))

open Classical in
noncomputable def leastBudget (g s k : ℕ) : ℕ :=
  if exactPossible g s k then 0 else if 2 ≤ s ∨ 3 ≤ g then 1 else k+1

theorem Supply.perfect_iff (s : Supply D C) (hk : 0 < k) :
    (∃ X, Perfect D C X) ↔ exactPossible (Nat.card I) C.ncard k := by
  unfold exactPossible
  rcases Nat.even_or_odd C.ncard with ⟨h,e⟩|⟨h,e⟩
  · rw [ite_eq_left (by omega)]
    exact s.even_iff hk ⟨h,e⟩
  rw [ite_eq_right (by omega),show C.ncard / 2 = h by omega]
  exact s.odd_iff hk e

theorem Supply.minimum_iff (s : Supply D C) (hk : 0 < k) {l b : ℕ} (hb : 0 < b) :
    (∃ X, Partitioned X ∧ Efficient (exchangeable D C) X ∧
      Observers b l X (contours (exchangeable D C) X)) ↔
      leastBudget (Nat.card I) C.ncard k ≤ l := by
  classical
  unfold leastBudget
  by_cases a : exactPossible (Nat.card I) C.ncard k
  · obtain ⟨X,p,po,f⟩ := (s.perfect_iff hk).mpr a
    rw [ite_eq_left a]
    refine iff_of_true ⟨X,p,po,?_⟩ (Nat.zero_le _)
    exact fun j _ _ ↦ ⟨∅,empty_subset _,by simp,fun i _ ↦ by rw [sdiff_empty]; exact f i j⟩
  rw [ite_eq_right a]
  by_cases zero : l = 0
  · refine iff_of_false ?_ (by split <;> omega)
    rintro ⟨X,p,po,f⟩
    apply a
    refine (s.perfect_iff hk).mp ⟨X,p,po,?_⟩
    intro i j
    obtain ⟨R,_,m,w⟩ := Observers.ef hb f i j
    have empty := (ncard_eq_zero (toFinite R)).mp (by omega)
    simpa [empty] using w
  rcases le_or_gt l k with t|t
  · rw [s.positive_iff hk (by omega) t hb]
    split <;> omega
  obtain ⟨i⟩ := ‹Nonempty I›
  let E (j : I × Bool) := if j = (i,true) then C else ∅
  have shares : Shares C E := by
    refine ⟨?_,fun j ↦ by unfold E; split <;> simp,fun x h ↦ ⟨(i,true),by simp [E,h]⟩⟩
    intro j v x u w
    have u : j = (i,true) ∧ x ∈ C := by simpa [E] using u
    have w : v = (i,true) ∧ x ∈ C := by simpa [E] using w
    exact u.1.trans w.1.symm
  obtain ⟨X,p,po,_,f⟩ := s.large shares hk
  exact iff_of_true ⟨X,p,po,common_observers f t⟩ (by split <;> omega)

/-- Exact fairness disappears, returns and disappears again as supply
runs through the last three values around 2g - 2. -/
theorem Supply.last_window (s : Supply D C) (hk : 0 < k) (hg : 2 ≤ Nat.card I)
    (window : C.ncard + 3 = 2 * Nat.card I ∨ C.ncard + 2 = 2 * Nat.card I ∨
      C.ncard + 1 = 2 * Nat.card I) :
    (∃ X, Perfect D C X) ↔ C.ncard + 2 = 2 * Nat.card I := by
  rcases window with e|e|e
  · rw [s.odd_iff hk (h := Nat.card I - 2) (by omega),
      show Nat.card I - (Nat.card I - 2 + 2) = 0 by omega,mul_zero]
    omega
  · rw [s.even_iff hk ⟨Nat.card I - 1,by omega⟩]
    omega
  exact iff_of_false (fun ⟨_,p⟩ ↦ by have := s.exact_cap p; omega) (by omega)

end FairMany.PairBlock
