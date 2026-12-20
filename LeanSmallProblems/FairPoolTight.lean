module

public import LeanSmallProblems.FairPoolExample

/-! A bound on the sum of bonuses forces every possible improvement
to change the demands of all groups. -/
@[expose] public section
namespace FairMany.Pool.Example
open Set

variable {n : ℕ} {Y : Agent n → Set (Stock n)}

lemma local_hits (hn : 0 < n) (h : demand (C n) quota Y ≤ (C n).ncard)
    (j : Agent n) (same : Y j = initial n j) :
    ∑ i, hit i (Y i) ≤ n := by
  have lo (i : Agent n) : n * hit i (Y i) ≤ units (C n) quota i (Y i) := by
    have := (quota_bound i).1
    unfold hit
    split <;> simp; omega
  have upper := (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ lo i)).trans h
  rw [← Finset.mul_sum,size_C] at upper
  have bound := Nat.le_of_mul_le_mul_left upper hn
  by_contra! many
  have eq : (∑ i, hit i (Y i)) = n + 1 := by omega
  have tight : ∀ i, n * hit i (Y i) = units (C n) quota i (Y i) := by
    have t : ∑ i, n * hit i (Y i) = ∑ i, units (C n) quota i (Y i) := by
      apply le_antisymm (Finset.sum_le_sum (fun i _ ↦ lo i))
      rw [← Finset.mul_sum,eq,← size_C]
      exact h
    exact fun i ↦ (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ lo i)).mp t i (Finset.mem_univ _)
  have left (i : Fin n) : hit (.inl i) (Y (.inl i)) = 0 := by
    have := tight (.inl i)
    unfold hit at *
    split at this
    · rename_i e
      rw [e,quota] at this
      omega
    split <;> first | contradiction | rfl
  have right (i : Fin (n + 1)) : hit (.inr i) (Y (.inr i)) = 1 := by
    have t : ∑ i : Fin (n + 1), hit (.inr i) (Y (.inr i)) = ∑ _ : Fin (n + 1), (1 : ℕ) := by
      rw [Fintype.sum_sum_type] at eq
      simpa [left] using eq
    exact (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ by unfold hit; split <;> omega) |>.mp t)
      i (Finset.mem_univ _)
  cases j with
  | inl i => have := left i; rw [same,hit_left] at this; omega
  | inr i => have := right i; rw [same,hit_right hn] at this; omega

lemma bonus_limit (hn : 0 < n) (h : demand (C n) quota Y ≤ (C n).ncard)
    (j : Agent n) (same : Y j = initial n j) :
    ∑ i, bonus i (Y i) ≤ ∑ i, bonus i (initial n i) := by
  have each (i : Agent n) :
      bonus i (Y i) ≤ units (C n) quota i (Y i) + hit i (Y i) := by
    unfold bonus hit
    split <;> simp; omega
  have m := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ each i
  rw [Finset.sum_add_distrib] at m
  apply m.trans
  apply (Nat.add_le_add h (local_hits hn h j same)).trans
  rw [size_C,Fintype.sum_sum_type]
  apply le_of_eq
  simp [bonus,hit_left,hit_right hn,quota]
  ring

theorem passes (hn : 0 < n) :
    Tests value (fun _ ↦ ∅) (C n) quota id (initial n) (2*n) := by
  intro S sz Z outside _ h w
  have missing : ∃ j, j ∉ S := by
    by_contra! full
    have e : S = Finset.univ := Finset.eq_univ_of_forall full
    rw [e,Finset.card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at sz
    omega
  obtain ⟨j,no⟩ := missing
  have b := bonus_limit hn h j (outside j no)
  have t := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ w i
  have form (W : Agent n → Set (Stock n)) :
      ∑ i, value i (W i) = Flow.cost W + ∑ i, bonus i (W i) := Finset.sum_add_distrib
  rw [form,form] at t
  refine ⟨by omega,fun e i ↦ ?_⟩
  have equal : ∑ j, value j (initial n j) = ∑ j, value j (Z j) := by
    rw [form,form]; omega
  exact ((Finset.sum_eq_sum_iff_of_le (fun i _ ↦ w i)).mp equal i (Finset.mem_univ _)).ge

end FairMany.Pool.Example
