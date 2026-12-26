module
public import LeanSmallProblems.BlackHoles.RotationFloorReset

/-! # The moving barrier and the critical coefficient four
See notes/rotation-critical.md for the radial hypotheses and analytic steps.
-/
@[expose] public section
noncomputable section
namespace RotationFloorRatioBarrier
open Set Real Finset

theorem initial {B K E D s : ℝ} (ps : 0 < s)
    (reserve : 4 * s ^ 2 ≤ B * E) (offset : B * D = B * E - K ^ 2) :
    4 ≤ (K ^ 2 + B * D) / s ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem compensation {Δ β z j : ℝ}
    (pz : 0 ≤ z) (pj : 0 ≤ j) (ub : β ≤ 1)
    (growth : Δ = 2 * (4 + z) * z * (1 + j) + |β - 1 / 2|) :
    0 ≤ 1 + 2 * Δ - (4 + z) * (β / 2 + z * (1 + j)) := by
  rw [growth]
  nlinarith only [le_abs_self (β - 1 / 2),
    mul_le_mul_of_nonneg_right ub pz, pz, sq_nonneg z,
    mul_nonneg pz pj, mul_nonneg (sq_nonneg z) pj]

/-- Expansion of the quotient derivative after multiplication by s². -/
theorem identity (B dB K D s g c a J Δ : ℝ) :
    (2 * K * ((1 + Δ) * K) + dB * D + B * (c * D + a * s ^ 2 - J * K ^ 2))
      - 2 * (1 + g) * (K ^ 2 + B * D) =
    -(1 + 2 * g) * (K ^ 2 + B * D) + B * a * s ^ 2 + dB * D +
      (1 + 2 * Δ - B * J) * K ^ 2 + B * (c - 1) * D := by ring

theorem lower {Q Qd D s B dB K g c a J Δ z : ℝ} (ps : 0 < s)
    (pd : 0 ≤ D) (pb : 4 ≤ B) (pc : 1 ≤ c)
    (pz : 0 ≤ z) (slope : -(z / 32) ≤ dB)
    (comp : 0 ≤ 1 + 2 * Δ - B * J)
    (defQ : Q * s ^ 2 = K ^ 2 + B * D)
    (eq : Qd * s ^ 2 =
      (2 * K * ((1 + Δ) * K) + dB * D + B * (c * D + a * s ^ 2 - J * K ^ 2))
        - 2 * (1 + g) * (K ^ 2 + B * D)) :
    -(1 + 2 * g) * Q + B * a - z / 128 * Q ≤ Qd := by
  rw [identity, ← defQ] at eq
  have h : 4 * D ≤ Q * s ^ 2 := by nlinarith [sq_nonneg K]
  apply le_of_mul_le_mul_right _ (show 0 < s ^ 2 by positivity)
  nlinarith only [eq, mul_le_mul_of_nonneg_right slope pd,
    mul_le_mul_of_nonneg_left h pz, mul_nonneg comp (sq_nonneg K),
    mul_nonneg (mul_nonneg (show 0 ≤ B by linarith) (sub_nonneg.mpr pc)) pd]

theorem lastBand {Q Qd g z A loss : ℝ} (uq : Q ≤ 2) (pg : 0 ≤ g) (pz : 0 ≤ z)
    (lead : 1 + z / 4 - loss ≤ A)
    (bd : -(1 + 2 * g) * Q + A - z / 128 * Q ≤ Qd) :
    -(Q - 1) + z / 8 - (4 * g + loss) ≤ Qd := by
  nlinarith

theorem margin {B D K s j z a β c : ℝ}
    (pd : 0 ≤ D) (pa : 0 ≤ a) (pb : 0 ≤ B)
    (ub : β ≤ 1) (ha : a ≤ β / 2)
    (safe : s ^ 2 ≤ K ^ 2 + B * D) :
    c * D + a * s ^ 2 - (β / 2 + z * (1 + j)) * K ^ 2 ≤
      (c + B / 2) * D - z * (1 + j) * K ^ 2 := by
  nlinarith only [mul_le_mul_of_nonneg_left safe pa,
    mul_le_mul_of_nonneg_right ha (sq_nonneg K),
    mul_le_mul_of_nonneg_right (show a ≤ 1 / 2 by linarith) (mul_nonneg pb pd)]

end RotationFloorRatioBarrier
