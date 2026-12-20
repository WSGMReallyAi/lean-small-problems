module
public import LeanSmallProblems.BlackHoles.RotationScaleRate

/-! # Coupled radial and axial stress balances -/
@[expose] public section
noncomputable section
namespace RotationAxisDamping

theorem stress {ρ dr e k z : ℝ} (h : dr = ρ * (e - 2 * z)) :
    ρ * (2 * k - e) + dr = 2 * ρ * (k - z) := by
  linarith

theorem average {q q' d k h : ℝ}
    (h₁ : 2 * k - d = -2 * q' - 2 * q) (h₂ : q' = h - k) :
    q = d / 2 - h := by
  linarith

theorem damping {d' h' q' m n h : ℝ}
    (h₁ : d' = 2 * m - 2 * n) (h₂ : q' = h - m)
    (h₃ : q' = d' / 2 - h') :
    h' + h = 2 * m - n := by
  linarith

theorem split {h' h m n : ℝ} (hs : h' + h = 2 * m - n) :
    h' + h + (n - m ^ 2 / 2) + (m - 2) ^ 2 / 2 = 2 := by
  linarith

theorem barrier {m : ℝ} (hm : 2 < m) :
    (m - 2) ^ 3 / (6 * m) + m * ((m - 2) ^ 2 * (m + 1) / (3 * m ^ 2)) =
      (m - 2) ^ 2 / 2 := by
  have h : 0 < m := by linarith
  field_simp
  ring

theorem lyapunov {h h' m m' b p n : ℝ}
    (h₁ : h' + h = 2 * m - n) (h₂ : m' ≤ m) (h₃ : 0 ≤ p)
    (h₄ : b + m * p ≤ (m - 2) ^ 2 / 2) :
    h' + p * m' + (h + b) + (n - m ^ 2 / 2) ≤ 2 := by
  linarith only [h₁, h₄, mul_le_mul_of_nonneg_left h₂ h₃]

theorem cubic {h m b : ℝ} (hm : 2 < m)
    (hb : b = (m - 2) ^ 3 / (6 * m)) (hh : 0 ≤ h)
    (h₁ : h + b ≤ 5 / 2) : m < 7 := by
  by_contra! H
  have hp : 0 < m := by linarith
  have hx : (m - 2) ^ 3 ≤ 5 / 2 * (6 * m) := by
    apply (div_le_iff₀ (by positivity : 0 < 6 * m)).mp
    linarith
  linarith only [hx, H, sq_nonneg (m - 7), pow_nonneg (sub_nonneg.mpr H) 3]

theorem radial_budget {h₀ h₁ k m n : ℝ}
    (h : h₁ - h₀ + k = 2 * m - n) (ha : 0 ≤ h₁) (hb : h₀ ≤ 5 / 2)
    (hk : 0 ≤ k) (hm : m ≤ 7) : n ≤ 17 := by
  linarith

end RotationAxisDamping
