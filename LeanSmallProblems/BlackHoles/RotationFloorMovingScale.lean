module
public import LeanSmallProblems.BlackHoles.RotationFloorReset

/-! # Ratio variables on the moving zero-orbit scale
See notes/rotation-critical.md for the radial hypotheses and analytic steps.
-/
@[expose] public section
noncomputable section
namespace RotationFloorMovingScale
open Set Real Finset

theorem split {u r s v p α : ℝ} (pu : 0 < u) (pr : 0 < r)
    (rad : u ^ 2 = r ^ 2 + s ^ 2) :
    α * v * p * (u / r) = α * v * p + α * v * p / (r * (r + u)) * s ^ 2 := by
  field_simp
  nlinarith only [congrArg (fun y => α * v * p * y) rad]

theorem secant {R r P p : ℝ} (pp : 0 < p) (pq : 0 ≤ P)
    (eq : R ^ 2 + P ^ 2 = r ^ 2 + p ^ 2) :
    p - P = (R + r) / (P + p) * (R - r) := by
  field_simp
  linarith

theorem speedLoss {v p r z : ℝ} (pv : 0 < v) (pp : 0 ≤ p)
    (lr : 1 ≤ r) (ur : r ≤ 1 + z) (uz : z ≤ 1)
    (shell : r ^ 2 + p ^ 2 = 1 + v ^ 2) :
    v ^ 2 / (1 + v ^ 2) - v * p / (1 + v ^ 2) ≤ 3 * z := by
  have h : p ≤ v := by nlinarith
  have u : v ^ 2 - v * p ≤ 3 * z := by
    nlinarith [mul_nonneg pp (sub_nonneg.mpr h)]
  rw [← sub_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg v) (show 0 ≤ z by linarith)]

theorem denom {r z u s : ℝ} (lr : 1 ≤ r) (ur : r ≤ 1 + z) (uz : z ≤ 1)
    (pu : 0 ≤ u) (rad : u ^ 2 = r ^ 2 + s ^ 2) :
    2 ≤ r * (r + u) ∧ r * (r + u) - 2 ≤ 6 * z + s ^ 2 := by
  have h : r ≤ u := by nlinarith
  constructor <;> nlinarith [sq_nonneg (u - r)]

/-- Only an additive O(z+s²) is lost from the exact leading value β/2. -/
theorem leading {β N v z s : ℝ} (hb : β ≤ 1) (hn : 2 ≤ N)
    (cost : N - 2 ≤ 6 * z + s ^ 2) (vz : β - v ≤ 3 * z)
    (pz : 0 ≤ z) :
    β / 2 - v / N ≤ 3 * z + s ^ 2 := by
  rw [sub_le_iff_le_add', ← sub_le_iff_le_add, le_div_iff₀ (by linarith : 0 < N)]
  nlinarith only [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hn),
    cost, vz, mul_le_mul_of_nonneg_left hn (show 0 ≤ 3 * z + s ^ 2 by positivity),
    sq_nonneg s]

theorem slow {R r P p : ℝ} (lr : 1 ≤ r) (ur : r ≤ R)
    (shell : R ^ 2 + P ^ 2 = r ^ 2 + p ^ 2) :
    2 * (R - r) ≤ p ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ur) (show 0 ≤ R + r - 2 by linarith), sq_nonneg P]

end RotationFloorMovingScale
