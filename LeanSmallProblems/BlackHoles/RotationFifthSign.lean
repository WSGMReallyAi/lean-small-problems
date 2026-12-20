module
public import LeanSmallProblems.BlackHoles.RotationDecision
public import Mathlib.Tactic.FieldSimp

/-! # Elimination of the transverse shift and sign of the effective fifth term -/
@[expose] public section
namespace RotationFifthSign

theorem eliminate {c b m w d q a t k : ℝ} (hc : c ≠ 0)
    (ha : a * d = q) (hk : k + b * q = 0) (ht : 6 * c * t + 4 * b = 0) :
    d * (w * m + (3 * c * t ^ 2 + 4 * b * t) * (m - a * q)) =
    (w - 4 * b ^ 2 / (3 * c)) * (d * m) + 4 * k ^ 2 / (3 * c) := by
  have he : t = -(2 * b) / (3 * c) :=
    (eq_div_iff (mul_ne_zero (by norm_num) hc)).mpr (by linarith)
  have hf : k = -b * q := by linarith
  rw [he, hf, ← ha]
  field_simp
  ring

theorem fifth_moment (x c : ℝ) :
    x * (x ^ 2 - c) ^ 2 = x ^ 5 - 2 * c * x ^ 3 + c ^ 2 * x := by ring

theorem product {r d m z : ℝ} (hr : 0 < r) (hu : r ≤ 1 / 50)
    (hz : 1 / 2 ≤ z ^ 2) (hd : |d| * r ≤ 2) (hm : |m| ≤ r ^ 2) :
    |d * m / z ^ 2| ≤ 2 / 25 := by
  rw [abs_div, abs_of_nonneg (sq_nonneg z), abs_mul, div_le_iff₀ (by linarith)]
  calc
    _ ≤ |d| * r ^ 2 := mul_le_mul_of_nonneg_left hm (abs_nonneg _)
    _ ≤ 2 * r := by nlinarith [mul_le_mul_of_nonneg_right hd hr.le]
    _ ≤ _ := by linarith

theorem quartic_ratio {k v b : ℝ} (hk : 418 / 1000 ≤ k ∧ k ≤ 419 / 1000)
    (hv : 332 / 1000 ≤ v ∧ v ≤ 334 / 1000) (hb : k + b * v = 0) :
    -(127 / 100) < b ∧ b < -(125 / 100) := by
  constructor
  · by_contra! he
    nlinarith [mul_le_mul_of_nonneg_right he (show 0 ≤ v by linarith [hv.1])]
  by_contra! he
  nlinarith [mul_le_mul_of_nonneg_right he (show 0 ≤ v by linarith [hv.1])]

theorem coefficient {c b w : ℝ} (hc : -(125 / 1000) < c ∧ c < -(124 / 1000))
    (hb : -(127 / 100) < b ∧ b < -(125 / 100))
    (hw : -22 < w ∧ w < -12) : |w - 4 * b ^ 2 / (3 * c)| < 7 := by
  have h : 0 < -(3 * c) := by linarith [hc.2]
  have hu : 4 * b ^ 2 / -(3 * c) < 18 := by
    rw [div_lt_iff₀ h]
    nlinarith [hc.2, hb.1, hb.2]
  have hl : 16 < 4 * b ^ 2 / -(3 * c) := by
    rw [lt_div_iff₀ h]
    nlinarith [hc.1, hb.2]
  rw [div_neg] at hu hl
  rw [abs_lt]
  constructor <;> linarith [hw.1, hw.2]

theorem sign {c k a d m v : ℝ} (hc : -(125 / 1000) < c ∧ c < -(124 / 1000))
    (hk : 418 / 1000 ≤ k) (ha : |a| < 7) (hp : |d * m| ≤ 2 / 25)
    (he : d * v = a * (d * m) + 4 * k ^ 2 / (3 * c)) : d * v < -1 := by
  have h : 0 < -(3 * c) := by linarith [hc.2]
  have hh : 9 / 5 < 4 * k ^ 2 / -(3 * c) := by
    rw [lt_div_iff₀ h]
    nlinarith [hc.1]
  rw [div_neg] at hh
  have hu := mul_le_mul ha.le hp (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hu
  linarith [le_abs_self (a * (d * m))]

theorem residual (a b c t : ℝ) :
    (a + b * t + c * t ^ 2) ^ 2 =
      a ^ 2 + 2 * a * b * t + (b ^ 2 + 2 * a * c) * t ^ 2 +
      2 * b * c * t ^ 3 + c ^ 2 * t ^ 4 := by ring

end RotationFifthSign
