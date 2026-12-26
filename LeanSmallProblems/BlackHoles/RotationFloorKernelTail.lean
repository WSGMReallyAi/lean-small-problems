module
public import LeanSmallProblems.BlackHoles.RotationFloorReset

/-! # Integrable two-sided controls for the long interval
See notes/rotation-critical.md for the radial hypotheses and analytic steps.
-/
@[expose] public section
noncomputable section
namespace RotationFloorKernelTail
open Set Real Finset

/-- Growth on an interval is bounded by a smooth term and a discounted
square-root term. The latter has exponent 1/2-b-θ/2 > θ. -/
theorem exponents {t : ℝ} (pt : 0 ≤ t) :
    exp (-(1 / 2 - 1 / 16) * t) * exp (t / 64) ≤ exp (-t / 32) ∧
    exp (-(1 / 4 - 1 / 32) * t) ≤ exp (-t / 32) := by
  rw [← exp_add, exp_le_exp, exp_le_exp]
  constructor <;> linarith

/-- Duhamel kernel summed from an arbitrary starting time. -/
theorem past {x e : ℝ} {h : ℕ → ℝ} {a b : ℝ} {n : ℕ}
    (px : 0 ≤ x) (pe : 0 ≤ e)
    (pa : 0 ≤ a) (ua : a < 1) (pb : 0 ≤ b) (ub : b < 1)
    (bd : ∀ i < n, h i ≤ x * a ^ i + e * b ^ i) :
    ∑ i ∈ range n, h i ≤ x * (1 - a)⁻¹ + e * (1 - b)⁻¹ := by
  apply le_trans (sum_le_sum (s := range n) fun i hi => bd i (mem_range.mp hi))
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have ha := (summable_geometric_of_lt_one pa ua).sum_le_tsum (range n)
    (fun i _ => pow_nonneg pa i)
  have hb := (summable_geometric_of_lt_one pb ub).sum_le_tsum (range n)
    (fun i _ => pow_nonneg pb i)
  rw [tsum_geometric_of_lt_one pa ua] at ha
  rw [tsum_geometric_of_lt_one pb ub] at hb
  exact add_le_add (mul_le_mul_of_nonneg_left ha px) (mul_le_mul_of_nonneg_left hb pe)

theorem upperVelocity {R z s K B D C x : ℝ} (eq : R = 1 + z)
    (small : z ≤ 2 * x) (lr : D ≤ R - 1) (pb : 0 ≤ B)
    (low : K ^ 2 ≤ C * x) (safe : s ^ 2 ≤ K ^ 2 + B * D) :
    s ^ 2 ≤ (C + 2 * B) * x := by nlinarith

/-- The final comparison starts with s² bounded by a fixed multiple of
K² + D. D can lose at most the integrated penalty before the test time. -/
theorem terminal {s u K B D E A M : ℝ} (pa : 0 ≤ A) (pb : 1 ≤ B)
    (_pu : 0 ≤ u) (init : u ≤ K + B * E) (price : E ≤ D + (M - K))
    (pk : 0 ≤ K) (growth : s ≤ A * u) :
    s ≤ A * B * (D + M) := by
  have h : K + B * E ≤ B * (D + M) := by nlinarith
  nlinarith only [growth, mul_le_mul_of_nonneg_left (init.trans h) pa]

theorem terminalAbsorb {s c C a M D K : ℝ} (p : 0 ≤ s) (pa : a ≤ 1)
    (pk : 0 ≤ K) (m : C + 1 ≤ M) (upper : s ≤ C * (D + K)) :
    c * D + a * s - M * K ≤ (c + C) * D - K := by
  nlinarith

end RotationFloorKernelTail
