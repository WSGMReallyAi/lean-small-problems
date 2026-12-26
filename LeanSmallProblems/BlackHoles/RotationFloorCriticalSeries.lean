module
public import LeanSmallProblems.BlackHoles.RotationFloorDiscount

/-! # Summing actual weighted gaps from uniform bounds on finite fibers
See notes/rotation-critical.md for the radial hypotheses and analytic steps.
-/
@[expose] public section
noncomputable section
namespace RotationFloorCriticalSeries
open Set Real Finset

open RotationFloorDiscount

theorem grouped {Y B : ℕ → ℝ} (label : ℕ → ℕ) (py : ∀ i, 0 ≤ Y i)
    (pb : ∀ n, 0 ≤ B n) (sb : Summable B)
    (bound : ∀ n t : ℕ, (∑ i ∈ range t with label i = n, Y i) ≤ B n) :
    Summable Y := by
  apply summable_of_sum_range_le py (c := ∑' n, B n)
  intro t
  let s := (range t).image label
  have inside : ∀ i ∈ range t, label i ∈ s := fun i hi => mem_image_of_mem label hi
  rw [← sum_fiberwise_of_maps_to inside Y]
  exact (sum_le_sum (fun n _ => bound n t)).trans (sb.sum_le_tsum s (fun n _ => pb n))

/-- E is the loss integrated against exp(-F/32) on each unit interval.
A includes exceptional bins, fixed positive heights and local costs.
The fiber inequality is an analytic hypothesis, cf. §§14–15. -/
theorem critical {e m E A F : ℕ → ℝ} {K : ℝ} (label : ℕ → ℕ)
    (pk : 0 ≤ K) (pa : ∀ n, 0 ≤ A n) (sa : Summable A) (pe : ∀ n, 0 ≤ E n)
    (budget : ∀ n, E n ≤ 32 * (exp (-F n / 32) - exp (-F (n + 1) / 32)))
    (bound : ∀ n t : ℕ,
      (∑ i ∈ range t with label i = n, exp (e i / 2) * √(m i - m (i + 1))) ≤
        A n + K * (∑' k : ℕ, exp (-(1 : ℝ) / 32) ^ k * E (n + k))) :
    Summable (fun i => exp (e i / 2) * √(m i - m (i + 1))) := by
  have s := (future decay.1.le decay.2 pe (primitive pe budget)).mul_left K
  refine grouped label (fun i => mul_nonneg (exp_pos _).le (sqrt_nonneg _)) ?_
    (sa.add s) bound
  intro n
  exact add_nonneg (pa n) (mul_nonneg pk (tsum_nonneg fun k =>
    mul_nonneg (pow_nonneg decay.1.le _) (pe _)))

end RotationFloorCriticalSeries
