module

public import LeanSmallProblems.GillLower
public import LeanSmallProblems.GillUpper

/-!
# Fixed-gap probabilistic automatic complexity of two equal runs

Gill, arXiv:2402.13376v4, Definitions 1.1–1.3 and Question 1.4.
The gap is strict. The minimum is taken separately for each word.
-/

@[expose] public section
noncomputable section
namespace Gill
open Filter Asymptotics Real List
variable {A : Type} {a b : A} {δ : ℝ}

/-- The least number of states for which a machine wins by more than δ. -/
def states (w : List A) (δ : ℝ) (hd : δ < 1) : ℕ :=
  (exact_exists w hd).choose

theorem states_exact (w : List A) (hd : δ < 1) : Exact (states w δ hd) w δ :=
  (exact_exists w hd).choose_spec

theorem states_le {k : ℕ} {w : List A} (hd : δ < 1) (hk : Can k w δ) :
    states w δ hd ≤ k :=
  le_of_not_gt fun h => (states_exact w hd).2 k h hk

/-- Sharp growth for fixed positive gap on aⁿbⁿ over any alphabet with a ≠ b. -/
theorem two_runs_theta (ab : a ≠ b) (hδ : 0 < δ) (hd : δ < 1) :
    (fun n : ℕ => (states (replicate n a ++ replicate n b) δ hd : ℝ))
      =Θ[atTop] (fun n : ℕ => (log n) ^ 2 / log (log n)) := by
  have tend : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have pos := tend.eventually (eventually_gt_atTop 0)
  constructor
  · obtain ⟨C, _, bound⟩ := Growth.upper ab hd
    apply IsBigO.of_bound C
    filter_upwards [pos, bound] with n hn h
    obtain ⟨k, hk, cost⟩ := h
    change 0 < log (log n) at hn
    simp only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg
      (div_nonneg (sq_nonneg (log n)) hn.le)]
    rw [← mul_div_assoc, le_div_iff₀ hn]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (states_le hd hk)) hn.le).trans cost
  · apply IsBigO.of_bound 2688
    filter_upwards [pos, Growth.lower ab hδ] with n hn h
    change 0 < log (log n) at hn
    simp only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg
      (div_nonneg (sq_nonneg (log n)) hn.le)]
    rw [div_le_iff₀ hn]
    exact h _ (states_exact _ hd).1

end Gill
