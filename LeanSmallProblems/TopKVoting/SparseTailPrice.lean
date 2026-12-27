module

public import LeanSmallProblems.TopKVoting.SparseReserve

/-! # A finite tail estimate with a variable monotone price -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseTailPrice

variable {A : Type} [Fintype A]

/-- The tail bound is needed only at positive heights. The increments of
the price are paid at the *upper* endpoint, even when many heights tie. -/
theorem tail (x z : A → ℝ) (hx : ∀ a, 0 ≤ x a) (M : ℝ) (hM : 0 ≤ M)
    (hz : ∀ a, 0 ≤ z a ∧ z a ≤ M)
    (g F L : ℝ → ℝ) (hg : g 0 = 0)
    (ht : ∀ t, 0 < t → t ≤ M → ∑ a ∈ univ.filter (fun a => t ≤ z a), x a ≤ F t)
    (step : ∀ s t, 0 ≤ s → s ≤ t → t ≤ M →
      g s ≤ g t ∧ 0 ≤ L t - L s ∧ F t * (g t - g s) ≤ L t - L s) :
    ∑ a, x a * g (z a) ≤ L M - L 0 := by
  classical
  suffices H : ∀ U : Finset A, ∀ s : ℝ, 0 ≤ s → s ≤ M → (∀ a ∈ U, s < z a) →
      ∑ a ∈ U, x a * (g (z a) - g s) ≤ L M - L s by
    have he := H (univ.filter fun a => 0 < z a) 0 le_rfl hM fun a ha => (mem_filter.mp ha).2
    simp only [hg,sub_zero] at he
    refine le_trans (le_of_eq ?_) he
    rw [sum_filter]
    refine sum_congr rfl fun a _ => ?_
    split
    · rfl
    next h => rw [le_antisymm (le_of_not_gt h) (hz a).1,hg,mul_zero]
  intro U
  induction U using Finset.strongInductionOn
  next U ih =>
    intro s hs hsm hu
    rcases U.eq_empty_or_nonempty with rfl|hne
    · simpa using (step s M hs hsm le_rfl).2.1
    obtain ⟨a,ha,hmin⟩ := exists_min_image U z hne
    have hsa := hu a ha
    have hta := hs.trans_lt hsa
    have ham := (hz a).2
    have hsub : U.filter (fun j => z a < z j) ⊂ U :=
      filter_ssubset.mpr ⟨a,ha,lt_irrefl _⟩
    have he := ih _ hsub (z a) hta.le ham fun j hj => (mem_filter.mp hj).2
    have hf : ∑ j ∈ U, x j * (g (z j) - g (z a)) ≤ L M - L (z a) := by
      refine le_trans (le_of_eq ?_) he
      rw [sum_filter]
      refine sum_congr rfl fun j hj => ?_
      split
      · rfl
      next h => rw [le_antisymm (le_of_not_gt h) (hmin j hj),sub_self,mul_zero]
    have hw : ∑ j ∈ U, x j ≤ F (z a) :=
      (sum_le_sum_of_subset_of_nonneg
        (show U ⊆ univ.filter fun j => z a ≤ z j from fun j hj =>
          mem_filter.mpr ⟨mem_univ _,hmin j hj⟩)
        (fun j _ _ => hx j)).trans (ht _ hta ham)
    obtain ⟨hl,_,hp⟩ := step s (z a) hs hsa.le ham
    have hi := (mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hl)).trans hp
    simp only [mul_sub,sum_sub_distrib,← sum_mul] at hf hi ⊢
    linarith only [hf,hi]

end TopKVoting.SparseTailPrice
