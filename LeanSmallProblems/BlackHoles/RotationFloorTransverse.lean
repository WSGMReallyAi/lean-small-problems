module
public import LeanSmallProblems.BlackHoles.RotationFloorReset

/-! # Shot comparison in variables W and k
See notes/rotation-shoot.md for the radial hypotheses and analytic steps.
-/
@[expose] public section
noncomputable section
namespace RotationFloorTransverse
open Set Real Finset

theorem before {V W w p q : ℝ} (pw : 0 ≤ W) (le : W ≤ w)
    (pp : 0 ≤ p) (_pq : 0 ≤ q) (a : W ^ 2 + p ^ 2 = V ^ 2)
    (b : w ^ 2 + q ^ 2 = V ^ 2) : q ≤ p ∧ w * (w - W) ≤ p ^ 2 := by
  constructor <;> nlinarith [mul_nonneg pw (sub_nonneg.mpr le)]

theorem difference {W Y u k p q : ℝ} (pw : 0 < W) (pu : 0 < u) (pp : 0 < p)
    (pq : 0 ≤ q) (radial : u ^ 2 = W ^ 2 + k ^ 2)
    (shell : W ^ 2 + p ^ 2 = Y ^ 2 + q ^ 2) :
    u * p / (2 * W) - q / 2 =
      (Y + W) / (2 * (p + q)) * (Y - W) + k ^ 2 * p / (2 * W * (u + W)) := by
  have h : p - q = (Y + W) / (p + q) * (Y - W) := by
    field_simp
    linarith
  have j : (u - W) = k ^ 2 / (u + W) := by
    field_simp
    linarith
  calc
    _ = (p - q) / 2 + (u - W) * p / (2 * W) := by field_simp; ring
    _ = _ := by rw [h, j]; field_simp

theorem entrance {W u k K p q : ℝ} (pw : 0 < W) (pu : 0 < u) (wu : W ≤ u)
    (uk : u ≤ K) (pq : q ≤ p) (pp : 0 ≤ p)
    (radial : u ^ 2 = W ^ 2 + k ^ 2) :
    k ^ 2 * p / (4 * K ^ 2) ≤ u * p / (2 * W) - q / 2 := by
  have pk := pu.trans_le uk
  have h : k ^ 2 ≤ 2 * K * (u - W) := by
    nlinarith [mul_nonneg (show 0 ≤ 2 * K - u - W by linarith) (sub_nonneg.mpr wu)]
  have g : k ^ 2 * W ≤ 2 * K ^ 2 * (u - W) := by
    nlinarith only [mul_le_mul_of_nonneg_right h pk.le,
      mul_le_mul_of_nonneg_left (wu.trans uk) (sq_nonneg k)]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right g pp,
    mul_le_mul_of_nonneg_left pq (show 0 ≤ K ^ 2 * W by positivity)]

theorem forcing {W u k p c V : ℝ} (pc : 0 < c) (cw : c ≤ W) (wu : W ≤ u)
    (pp : 0 ≤ p) (pv : p ≤ V) :
    k ^ 2 * p / (2 * W * (u + W)) ≤ k ^ 2 * V / (4 * c ^ 2) := by
  have pw := pc.trans_le cw
  have pu := pw.trans_le wu
  have h : 4 * c ^ 2 ≤ 2 * W * (u + W) := by nlinarith
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left pv
    (sq_nonneg k)) (by positivity : 0 ≤ 2 * W * (u + W))) ?_
  exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (pp.trans pv)) (by positivity) h

end RotationFloorTransverse
