module
public import LeanSmallProblems.BlackHoles.RotationFloorReset

/-! # Localizing the slow part of a continuum of shots
See notes/rotation-critical.md for the radial hypotheses and analytic steps.
-/
@[expose] public section
noncomputable section
namespace RotationFloorActiveSpeed
open Set Real Finset

theorem ordinary {d v p r : ℝ} (hd : 0 < d) (ud : d ≤ 1 / 4)
    (lo : 4 * √d ≤ v) (pr : 0 ≤ r) (ur : r ≤ 1 + 2 * d)
    (pp : 0 ≤ p) (shell : p ^ 2 + r ^ 2 = 1 + v ^ 2) :
    v / 2 ≤ p := by
  have h : 16 * d ≤ v ^ 2 := by
    nlinarith [sq_sqrt hd.le, pow_le_pow_left₀ (by positivity) lo 2]
  nlinarith [pow_le_pow_left₀ pr ur 2, sqrt_nonneg d]

theorem localized {v d : ℝ} (pd : 0 < d) (sd : d ≤ 1 / 100)
    (_pv : 0 ≤ v) (low : v ≤ 5 * √d) :
    2 * v / (1 + v ^ 2) ≤ 40 * √d * ((v - 1) ^ 2 / (1 + v ^ 2)) := by
  have s := sq_sqrt pd.le
  have u : v ≤ 1 / 2 := by nlinarith [sqrt_nonneg d]
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
  nlinarith only [low, mul_le_mul_of_nonneg_left
    (show 1 / 4 ≤ (v - 1) ^ 2 by nlinarith) (sqrt_nonneg d)]

theorem close {G d A l μ K : ℝ} (_pG : 0 ≤ G) (pK : 0 ≤ K)
    (pμ : 0 ≤ μ) (hit : G ≤ K ^ 2 * μ ^ 2)
    (width : μ ≤ 40 * √d * A) (small : A ≤ l) :
    √G ≤ 40 * K * √d * l := by
  have h : √G ≤ K * μ := by
    rw [sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  nlinarith only [h, mul_le_mul_of_nonneg_left width pK,
    mul_le_mul_of_nonneg_left small (show 0 ≤ K * √d by positivity)]

theorem aggregate {I : Finset ℕ} {w l d : ℕ → ℝ} {K P : ℝ}
    (kp : 0 ≤ K) (pp : 0 ≤ P)
    (loc : ∀ i ∈ I, w i ≤ K * √(d i) * l i)
    (height : ∀ i ∈ I, √(d i) ≤ P) (pl : ∀ i ∈ I, 0 ≤ l i)
    (budget : ∑ i ∈ I, l i ≤ 2) : ∑ i ∈ I, w i ≤ 2 * K * P := by
  calc
    _ ≤ ∑ i ∈ I, K * P * l i := sum_le_sum fun i hi =>
      (loc i hi).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (height i hi) kp) (pl i hi))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      nlinarith only [mul_le_mul_of_nonneg_left budget (show 0 ≤ K * P by positivity)]

end RotationFloorActiveSpeed
