module
public import LeanSmallProblems.BlackHoles.RotationFloorTreeShield

/-! # Restart after an interval of vanishing comparison speed
The true velocity at the restart, rather than at the left endpoint,
controls the loss. The memory is constant on the stationary part.
-/
@[expose] public section
noncomputable section
namespace RotationFloorRestart

theorem memory {p P k K : ℝ} (h : p / k = P / K) :
    (p ^ 2 - (0 : ℝ) ^ 2) / k ^ 2 = (P ^ 2 - (0 : ℝ) ^ 2) / K ^ 2 := by
  simp only [zero_pow (by decide : 2 ≠ 0), sub_zero, ← div_pow, h]

theorem restartRatio {P Q p q Y G S : ℝ}
    (ps : 0 < S) (hq : S / 2 ≤ Q) (order : Q ≤ P)
    (start : q ≤ Y * S) (drift : p - q ≤ P - Q)
    (last : P ^ 2 - Q ^ 2 ≤ G * S ^ 2) :
    p / P ≤ 4 * max Y G := by
  have pp : 0 < P := by linarith
  have sum : S ≤ P + Q := by linarith
  have diff : P - Q ≤ G * S := by
    apply (mul_le_mul_iff_left₀ ps).mp
    nlinarith only [last, mul_le_mul_of_nonneg_left sum (sub_nonneg.mpr order)]
  have pg : 0 ≤ G * S := by linarith
  have g : 0 ≤ G := nonneg_of_mul_nonneg_left pg ps
  have m := le_max_right Y G
  rw [div_le_iff₀ pp]
  linarith only [start, diff, drift, mul_le_mul_of_nonneg_right (le_max_left Y G) ps.le,
    mul_le_mul_of_nonneg_right m ps.le,
    mul_le_mul_of_nonneg_left (hq.trans order) (g.trans m)]

theorem inletDifference {P p q K k H : ℝ} (pp : 0 < P) (pc : 0 < p)
    (pq : 0 ≤ q) (pos : 0 ≤ H) (inlet : p ^ 2 - q ^ 2 ≤ k ^ 2 * H)
    (speed : p * K = P * k) :
    (p - q) * P ≤ (p / P) * H * K ^ 2 := by
  by_cases h : p ≤ q
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) pp.le).trans (by positivity)
  have h₁ : (p - q) * p ≤ k ^ 2 * H := by
    nlinarith only [inlet, mul_nonneg pq (sub_nonneg.mpr (not_le.mp h).le)]
  have eq : (p * K) ^ 2 * H = (P * k) ^ 2 * H := by rw [speed]
  field_simp
  apply (mul_le_mul_iff_left₀ pc).mp
  linarith only [eq, mul_le_mul_of_nonneg_right h₁ (sq_nonneg P)]

theorem platform {P Q p q K H δ : ℝ} (pK : 0 < K)
    (start : (p - q) * P ≤ (p / P) * H * K ^ 2)
    (diff : (P - Q) * P ≤ (p - q) * P + 2 * δ * K ^ 2) :
    (P ^ 2 - Q ^ 2) / K ^ 2 ≤ 2 * (p / P) * H + 4 * δ := by
  rw [div_le_iff₀ (sq_pos_of_pos pK)]
  linarith only [sq_nonneg (P - Q), start, diff]

theorem boostedCarry {H H' R G δ : ℝ}
    (ph : 0 ≤ H) (ratio : R ≤ 4 * G)
    (plat : H' ≤ 2 * R * H + 4 * δ) :
    H' ≤ 8 * G * H + 4 * δ := by
  linarith [mul_le_mul_of_nonneg_right ratio ph]

end RotationFloorRestart
