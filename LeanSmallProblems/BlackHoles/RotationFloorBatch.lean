module
public import LeanSmallProblems.BlackHoles.RotationFloorReset

/-! # Summing the short-gap estimates across all distance bins
See notes/rotation-shoot.md for the radial hypotheses and analytic steps.
-/
@[expose] public section
noncomputable section
namespace RotationFloorBatch
open Set Real Finset

/-- The primitive of exp(-F/2) dF. -/
theorem increment {a b : ℝ} (_h : a ≤ b) :
    (b - a) * exp (-b / 2) ≤ 2 * (exp (-a / 2) - exp (-b / 2)) := by
  have p := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((b - a) / 2))
    (exp_pos (-b / 2)).le
  rw [← exp_add, show (b - a) / 2 + -b / 2 = -a / 2 by ring] at p
  linarith

theorem entropy {w N : ℝ} (hw : 0 ≤ w) (pN : 0 < N) :
    w * (1 + log (1 / w)) ≤ w * (1 + log N) + 1 / N := by
  rcases hw.eq_or_lt with z|p
  · rw [← z, zero_mul, zero_mul, zero_add]
    positivity
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 / w / N by positivity)
  rw [log_div (by positivity) pN.ne'] at h
  have l := mul_le_mul_of_nonneg_left h p.le
  have eq : w * (1 / w / N) = 1 / N := by field_simp
  linarith

theorem logSum {w : ℕ → ℝ} {n : ℕ} {C : ℝ} (pos : ∀ i < n, 0 ≤ w i)
    (bd : ∑ i ∈ range n, w i ≤ C) :
    ∑ i ∈ range n, w i * (1 + log (1 / w i)) ≤
      C * (1 + log ((n : ℝ) + 1)) + 1 := by
  let N : ℝ := n + 1
  have pN : 0 < N := by unfold N; positivity
  have l : 0 ≤ log N := log_nonneg (by unfold N; simp)
  apply le_trans (sum_le_sum (s := range n) fun i hi => entropy (pos i (mem_range.mp hi)) pN)
  rw [sum_add_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right bd (by positivity)) ?_
  rw [← mul_div_assoc, div_le_iff₀ pN]
  unfold N
  linarith

theorem necessary {d c s U V : ℝ} (pu : 0 < U) (hc : 0 < c) (hd : 0 ≤ d)
    (h : V = (1 + d) * U) (ratio : c * V ≤ s) :
    c ^ 2 * V ^ 2 ≤ s ^ 2 := by
  have pv : 0 < V := by rw [h]; positivity
  simpa [mul_pow] using pow_le_pow_left₀ (mul_pos hc pv).le ratio 2

end RotationFloorBatch
