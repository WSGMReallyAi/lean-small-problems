module
public import LeanSmallProblems.BlackHoles.RotationMassArea

/-! # Horizon normalization, extremal regularity and resonance -/
@[expose] public section
noncomputable section
namespace RotationRangeHorizon

theorem normalize {x h b : ℝ} (hh : 0 < h) (hb : b = 1 / (h * Real.exp (x / 2))) :
    0 < b ∧ Real.exp (-x) / h ^ 2 = b ^ 2 ∧ h = Real.exp (-x / 2) / b := by
  rw [hb, neg_div, Real.exp_neg, Real.exp_neg]
  have he : Real.exp x = Real.exp (x / 2) ^ 2 := by
    rw [pow_two, ← Real.exp_add, add_halves]
  rw [he]
  refine ⟨by positivity, ?_, ?_⟩
  · field_simp
  · field_simp

theorem readout {b h x m : ℝ} (hb : 0 < b) (hh : 0 < h)
    (hx : x ≤ 0) (hm : m = h * (1 - b * x / 2)) : h ≤ m := by
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hh hb).le hx]

theorem compact {m h c : ℝ}
    (hc : m ^ 2 ≤ h ^ 2 + c ^ 2) : 2 * h * (m - h) ≤ c ^ 2 := by
  nlinarith [sq_nonneg (m - h)]

theorem invert_radius {R B P Q u : ℝ} (hr : 0 < R)
    (he : Q = -(R ^ 4 * u) * B / 4) :
    let L := R * B
    let D := B - P / R
    L - R * D = P ∧ Q / R ^ 3 = -L * u / 4 := by
  dsimp
  rw [he]
  constructor <;> field_simp
  ring

theorem constraint (r L P Q u v g : ℝ) (hQ : Q = -L * u / 4)
    (hv : 2 * r * u + r ^ 2 * v / 2 = 2 * g / L ^ 2) (hL : 0 < L) :
    -2 * r * (L - r * P) * Q + (2 * r * L ^ 2 + 2 * r ^ 2 * L * P) * u / 4 +
      r ^ 2 * L ^ 2 * v / 4 = g := by
  rw [hQ]
  have h := (eq_div_iff (by positivity : L ^ 2 ≠ 0)).mp hv
  linarith

theorem resonance {k h v a : ℝ} (ha : a ≠ 0) (hv : 0 < v)
    (he : k * (k + 1) * a = 2 * h * a / v) :
    2 * h / v = k * (k + 1) := by
  rw [div_eq_iff hv.ne']
  apply mul_right_cancel₀ ha
  have hp := (eq_div_iff hv.ne').mp he
  linarith

theorem eigenvalue {k h v : ℝ} (hk : 1 ≤ k) (hv : 0 < v)
    (he : 2 * h / v = k * (k + 1)) : v ≤ h := by
  have hg : 2 ≤ k * (k + 1) := by nlinarith
  rw [← he, le_div_iff₀ hv] at hg
  linarith

theorem integer_gap {k : ℕ} (hk : 0 < k) {b : ℝ} (hb : 0 < b) (hl : b < 1) :
    2 * b ^ 2 ≠ (k : ℝ) * ((k : ℝ) + 1) := by
  have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

end RotationRangeHorizon
