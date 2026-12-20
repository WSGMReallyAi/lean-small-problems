module
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

/-! # Moving lower bounds for the logarithmic growth rate in a rotating mode -/
@[expose] public section
noncomputable section
namespace RotationFloorGrowth

theorem rate {p e kinetic potential κ dp : ℝ}
    (he : e = kinetic + potential - κ ^ 2)
    (hd : dp = kinetic + κ ^ 2 - potential - 2 * p ^ 2)
    (hc : p ^ 2 ≤ kinetic) : -e ≤ dp := by
  linarith

theorem potentialBound {p e kinetic potential κ D : ℝ}
    (he : e = kinetic + potential - κ ^ 2)
    (hc : p ^ 2 ≤ kinetic) (hp : κ - D ≤ p) (hd : D ≤ κ / 2)
    (hk : 0 < κ) : potential ≤ 2 * κ * D + e := by
  have hh : (κ - D) ^ 2 ≤ p ^ 2 := by nlinarith
  nlinarith [sq_nonneg D]

theorem lowerContact {dp e d : ℝ} (hr : -e ≤ dp) (he : e < d) :
    0 < dp + d := by linarith

theorem upperContact {κ p C D d potential de : ℝ}
    (hk : 0 < κ) (hp : κ / 2 ≤ p) (hc : 0 ≤ C) (hc' : 2 * C ≤ κ)
    (hd : 0 < d) (hb : 4 * C * D < d)
    (hv : potential ≤ 2 * κ * D + d)
    (he : de ≤ C * potential - 2 * p * d) : de < 0 := by
  linarith [mul_le_mul_of_nonneg_left hv hc, mul_lt_mul_of_pos_left hb hk,
    mul_le_mul_of_nonneg_right hp hd.le, mul_le_mul_of_nonneg_right hc' hd.le]

theorem boundedShearContact {κ p b d potential de : ℝ}
    (hk : 0 < κ) (hp : κ / 2 ≤ p) (hd : 0 < d)
    (hv : 0 ≤ potential) (hs : 4 * b ^ 2 * potential < (κ * d) ^ 2)
    (he : de ≤ 2 * b * Real.sqrt potential - 2 * p * d) : de < 0 := by
  have hm : (2 * b * Real.sqrt potential) ^ 2 < (κ * d) ^ 2 := by
    rw [mul_pow,Real.sq_sqrt hv]
    nlinarith
  have h : 2 * b * Real.sqrt potential < κ * d := by
    by_contra! hl
    exact hm.not_ge (pow_le_pow_left₀ (by positivity) hl 2)
  linarith [mul_le_mul_of_nonneg_right hp hd.le]

theorem polynomialBarrier {κ b A z r potential : ℝ}
    (hk : 0 < κ) (ha : 0 < A) (hz : 0 < z)
    (hb : 3 * b ^ 2 < κ * A * r ^ 2)
    (hv : potential ≤ 3 * κ * (A * z ^ 2)) :
    4 * b ^ 2 * potential < (κ * (2 * A * r * z)) ^ 2 := by
  calc
    _ ≤ 4 * b ^ 2 * (3 * κ * (A * z ^ 2)) := by gcongr
    _ = (4 * κ * A * z ^ 2) * (3 * b ^ 2) := by ring
    _ < (4 * κ * A * z ^ 2) * (κ * A * r ^ 2) := by gcongr
    _ = _ := by ring

end RotationFloorGrowth
