module
public import LeanSmallProblems.BlackHoles.RotationFloorReset

/-! # From one real reset to the two-index critical estimate
See notes/rotation-chord.md for the radial hypotheses and analytic steps.
-/
@[expose] public section
noncomputable section
namespace RotationFloorCriticalCut
open Set Real Finset

theorem price {H J A U g Z F e n L C : ℝ}
    (ph : 0 < H) (pu : 0 < U) (pc : 0 < C) (pg : 0 ≤ g) (pz : 0 ≤ Z)
    (trial : 4 * H * A * g ≤ Z ^ 2) (early : Z * exp L ≤ 4 * (H - J))
    (anchor : U * exp (n + F) ≤ C ^ 2 * A) :
    exp (e / 2) * √g ≤ 2 * C * exp ((e - n - F - 2 * L) / 2) *
      ((H - J) / (√H * √U)) := by
  have h : 4 * H * U * g * exp (n + F) ≤ C ^ 2 * Z ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left anchor
      (show 0 ≤ 4 * H * g by positivity), mul_le_mul_of_nonneg_left trial (sq_nonneg C)]
  have b : (2 * √H * √U * √g * exp ((n + F) / 2)) ^ 2 ≤ (C * Z) ^ 2 := by
    rw [exp_half, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, sq_sqrt ph.le,
      sq_sqrt pu.le, sq_sqrt pg, sq_sqrt (exp_pos _).le]
    linarith
  have l := le_of_sq_le_sq b (by positivity)
  have m := mul_le_mul_of_nonneg_right l (exp_pos L).le
  have p := mul_le_mul_of_nonneg_left early pc.le
  have z : √H * √U * √g * exp ((n + F) / 2) * exp L ≤ 2 * C * (H - J) := by
    linarith
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  have w := mul_le_mul_of_nonneg_left z (exp_pos ((e - n - F - 2 * L) / 2)).le
  have eq : exp (e / 2) = exp ((e - n - F - 2 * L) / 2) * exp ((n + F) / 2) * exp L := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  rw [eq]
  linarith

theorem exponent {F e n L j r K : ℝ} (pk : 0 < K) (pf : 0 ≤ F)
    (left : e - n ≤ j + 1) (right : j ≤ L + 1) (count : r ≤ K * (1 + F + j)) :
    exp ((e - n - F - 2 * L) / 2) ≤ exp 2 * exp (-r * (1 / (4 * K))) *
      exp (-j * (1 / 4)) := by
  rw [← exp_add, ← exp_add, exp_le_exp]
  have b : r / K ≤ 1 + F + j := (div_le_iff₀ pk).mpr (by linarith)
  rw [show -r * (1 / (4 * K)) = -(r / K) / 4 by ring]
  linarith

theorem countWindow {r F j K base a : ℝ}
    (pk : 1 ≤ K) (pf : 0 ≤ F) (pj : 0 ≤ j)
    (pre : base ≤ K * (1 + F)) (tail : r ≤ base + j + a) (pa : 0 ≤ a) :
    r ≤ (K + a) * (1 + F + j) := by nlinarith

end RotationFloorCriticalCut
