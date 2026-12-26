module

public import Mathlib

/-!
# 共享同一比例界的二项式估计

允许上标及下标分别减小，用 Mathlib 的二项式部分和估计同时控制。
-/

@[expose] public section
namespace Erdos677.Alignment.Sieve
open Finset

theorem binomial_rate {a l r B : ℕ} (hl : l ≤ r) (ha : a ≤ B * r) (hb : 1 ≤ B) :
    a.choose l ≤ (3 * B) ^ r := by
  obtain rfl | hr := r.eq_zero_or_pos
  · obtain rfl := Nat.eq_zero_of_le_zero hl
    simp
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  apply (Nat.choose_le_choose l ha).trans
  have h₁ : ((B*r).choose l : ℝ) ≤ ∑ i ∈ range (r + 1), ((B*r).choose i : ℝ) :=
    single_le_sum (f := fun i ↦ ((B*r).choose i : ℝ)) (fun _ _ ↦ by positivity)
      (mem_range_succ_iff.mpr hl)
  have h₂ := h₁.trans (Real.sum_choose_le_exp_pow (Nat.le_mul_of_pos_left r hb))
  have h₃ : Real.exp 1 / r * (↑(B*r) : ℝ) ≤ 3 * B := by
    rw [Nat.cast_mul,← mul_assoc,mul_right_comm,div_mul_cancel₀ _ hr'.ne']
    exact mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (by positivity)
  exact_mod_cast h₂.trans (pow_le_pow_left₀ (by positivity) h₃ r)

end Erdos677.Alignment.Sieve
