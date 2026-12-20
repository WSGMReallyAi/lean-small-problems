module
public import LeanSmallProblems.BlackHoles.RotationMassArea

/-! # Conformal constraint weights and the exact radial mass increment -/
@[expose] public section
noncomputable section
namespace RotationDomainMass

theorem powers {n : ℝ} (hn : 2 < n) :
    let q := 4 / (n - 2)
    let p := 2 * n / (n - 2)
    1 + 2 * q - 2 * p = -3 ∧ 2 * p - q = 4 * (n - 1) / (n - 2) := by
  dsimp
  constructor <;> field_simp <;> ring

theorem linearize {q p T E B R G : ℝ} (h : R = G + T + E + B) :
    R - G - (1 + q - 2 * p) * T - (-3) * E - (1 - q) * B = (2 * p - q) * T + 4 * E + q * B := by
  rw [h]
  ring

theorem positive {q p T E B : ℝ} (hq : 0 < q) (hp : q < 2 * p)
    (ht : 0 ≤ T) (he : 0 ≤ E) (hb : 0 ≤ B) :
    0 ≤ (2 * p - q) * T + 4 * E + q * B := by
  have h := sub_pos.mpr hp
  positivity

theorem background {R H L : ℝ} (hr : 0 < R) :
    R * (R - (H + L - H * L / R)) = (R - H) * (R - L) := by
  field_simp
  ring

theorem change {R H L g k V V₀ m m₀ dm dm₀ : ℝ}
    (hr : 0 < R) (hm : m₀ = H + L - H * L / R)
    (ha : dm = g / 4 * R * (R - m) * k + g * V / R ^ 2)
    (hb : dm₀ = g * V₀ / R ^ 2) :
    dm - dm₀ + g / 4 * R * k * (m - m₀) =
    g / 4 * ((R - H) * (R - L) * k + 4 * (V - V₀) / R ^ 2) := by
  rw [ha,hb,hm,← background hr]
  ring

theorem factor {w d : ℝ → ℝ} {x k f : ℝ}
    (hw : HasDerivAt w (k * w x) x)
    (hd : HasDerivAt d (f - k * d x) x) :
    HasDerivAt (fun r => w r * d r) (w x * f) x := by
  convert hw.mul hd using 1
  ring

theorem compare {g R u v m₁ m₂ k V : ℝ} :
    (g / 4 * R * (R - m₂) * v * k + V) - (g / 4 * R * (R - m₁) * u * k + V) +
      g / 4 * R * v * k * (m₂ - m₁) = g / 4 * R * (R - m₁) * (v - u) * k := by ring

theorem picone {p g dg u du v : ℝ} (hg : 0 < g) :
    p * du ^ 2 - v * u ^ 2 = p * (du - dg / g * u) ^ 2 +
      (-v - p * (dg / g) ^ 2) * u ^ 2 + 2 * (p * dg / g) * u * du := by
  field_simp
  ring

theorem boundary {w dw p g dg u : ℝ} (hw : 0 ≤ dw) (hp : 0 ≤ p)
    (hg : 0 < g) (hd : dg ≤ 0) (hb : w = -(dw * p * dg / g) * u ^ 2) : 0 ≤ w := by
  rw [hb]
  exact mul_nonneg (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw hp) hd) hg.le)) (sq_nonneg _)

theorem hardy (t u v : ℝ) :
    t ^ 2 * v ^ 2 - u ^ 2 / 4 = (t * v + u / 2) ^ 2 - (u ^ 2 + 2 * t * u * v) / 2 := by ring

theorem nonlinear {γ s b A B C : ℝ} (hg : 0 < γ) (ha : 0 ≤ A)
    (he : B ≤ b * A) (hc : C = γ / 4 * (A - s ^ 2 * B))
    (hs : s ^ 2 * b ≤ 1) : 0 ≤ C := by
  rw [hc]
  apply mul_nonneg (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg s),
    mul_le_mul_of_nonneg_right hs ha]

end RotationDomainMass
