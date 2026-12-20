module

public import LeanSmallProblems.FairPoolTight

/-! The capacity bound is attained by strictly increasing preferences,
with one agent per group and a completely envy-free starting allocation. -/
@[expose] public section
namespace FairMany.Pool.Example
open Set

variable {n : ℕ}

theorem improves (hn : 0 < n) : ¬ Efficient value (initial n) := by
  intro po
  have enough : 2 * (n + 1) + 1 ≤ (C n)ᶜ.ncard := by
    have h := ncard_compl_add_ncard (C n)
    rw [size_C,Nat.card_sum,Nat.card_prod,Nat.card_prod] at h
    simp only [Nat.card_fin] at h
    have : (C n)ᶜ.ncard = n * (2 * (n + 1)) + 2 * (n + 1) := by
      rw [← Nat.add_one_mul]
      omega
    have := Nat.mul_pos hn (by omega : 0 < 2 * (n + 1))
    omega
  obtain ⟨B,b,m⟩ := exists_subset_card_eq enough
  let i : Fin n := ⟨0,hn⟩
  let Y : Agent n → Set (Stock n) := Sum.elim (fun _ ↦ B) (fun _ ↦ initial n (.inl i))
  have none (j : Fin n) : units (C n) quota (.inl j) (Y (.inl j)) = 0 := by
    have e : B ∩ C n = ∅ := eq_empty_of_forall_notMem fun _ x ↦ b x.1 x.2
    simp [Y,units,e]
  have yes (j : Fin (n + 1)) : units (C n) quota (.inr j) (Y (.inr j)) = n := by
    simp [Y,units,quota,inter_eq_self_of_subset_left (left_in i),size_left]
  have c : demand (C n) quota Y ≤ (C n).ncard := by
    rw [demand,Fintype.sum_sum_type,size_C]
    simp [none,yes,Nat.mul_comm]
  have w (j) : value j (initial n j) ≤ value j (Y j) := by
    cases j with
    | inl j =>
      have z : hit (.inl j) (Y (.inl j)) = 0 := by simp [hit,none,quota]
      have sz : (Y (.inl j)).ncard = 2 * (n + 1) + 1 := m
      simp [value,bonus,z,hit_left,quota,size_left,sz]; omega
    | inr j =>
      have z : hit (.inr j) (Y (.inr j)) = 1 := by simp [hit,yes,quota]
      have sz : (Y (.inr j)).ncard = n + 1 := size_left i
      simp [value,bonus,z,hit_right hn,quota,size_right,sz]; omega
  have h := necessary (substitutes n) (by simp) strict (full n) po
    (by simp [Feasible]) c w
  have lhs : Flow.cost (initial n) = n * (n + 1) + (n + 1) * (2 * (n + 1)) := by
    rw [Flow.cost,Fintype.sum_sum_type]
    simp [size_left,size_right]
  have rhs : Flow.cost Y = n * (2 * (n + 1) + 1) + (n + 1) * (n + 1) := by
    rw [Flow.cost,Fintype.sum_sum_type]
    simp [Y,m,size_left]
  have eq : Flow.cost (initial n) = Flow.cost Y + 1 := by rw [lhs,rhs]; ring
  have := h.1
  omega

/-- With d = n + 1 ≥ 2, all tests involving at most 2d - 2 groups
pass, yet a Pareto improvement exists. -/
theorem sharp (hn : 0 < n) :
    Partitioned (initial n) ∧ (∀ i, StrictMono (value (n := n) i)) ∧
    Substitutes value (fun _ ↦ ∅) (C n) quota ∧
    (∀ i : Agent n, load id quota i ≤ n + 1) ∧
    (∀ i j, value i (initial n j) ≤ value i (initial n i)) ∧
    Tests value (fun _ ↦ ∅) (C n) quota id (initial n) (width (n + 1) - 1) ∧
    ¬ Efficient value (initial n) := by
  classical
  refine ⟨full n,strict,substitutes n,?_,fair hn,?_,improves hn⟩
  · intro i
    simpa [load,Finset.sum_filter] using (quota_bound i).2
  rw [show width (n + 1) - 1 = 2 * n by unfold width; omega]
  exact passes hn

end FairMany.Pool.Example
