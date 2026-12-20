module
public import LeanSmallProblems.BlackHoles.RotationMassArea

/-! # Rotating pencils and a high angular momentum obstruction -/
@[expose] public section
noncomputable section
namespace RotationRangeMode

theorem pencil (s c e d z : ℂ) (hs : s ≠ 0) (he : e ≠ 0) :
    ((s * c + e / s * z + Complex.I * d) ^ 2 - s ^ 2 * c ^ 2) / e =
      2 * c * (z + Complex.I * (s / e * d)) + (e / s * z + Complex.I * d) ^ 2 / e := by
  field_simp
  ring

theorem gaussian (a b y : ℂ) :
    -( (-a * y - b) ^ 2 - a) + a ^ 2 * y ^ 2 + (2 * a * b) * y =
      a - b ^ 2 := by ring

theorem localization {d y ε : ℝ} (he : 0 < ε) :
    -(2 * y ^ 2 + 2 * d ^ 2) / ε ≤ -(y + d) ^ 2 / ε := by
  apply div_le_div_of_nonneg_right _ he.le
  nlinarith [sq_nonneg (y - d)]

theorem inverse_clash {C ρ : ℝ} (hc : 0 ≤ C) (h : C * ρ < 1)
    {E : Type*} [NormedAddCommGroup E] {A B : E → E} {v : E}
    (hv : ‖v‖ = 1) (hi : B (A v) = v)
    (hb : ∀ u, ‖B u‖ ≤ C * ‖u‖) (hr : ‖A v‖ ≤ ρ) : False := by
  have g := (hb (A v)).trans (mul_le_mul_of_nonneg_left hr hc)
  rw [hi,hv] at g
  exact h.not_ge g

theorem high_mode {m a s b h : ℝ} (ha : 0 < a) (hh : 0 < h) (hm : 0 ≤ m)
    (hcut : s ^ 2 * b ≤ h ^ 2 * (m ^ 2 / a ^ 2)) :
    s ^ 2 * b < h ^ 2 * (1 / 4 + m * (m + a) / a ^ 2) := by
  refine hcut.trans_lt (mul_lt_mul_of_pos_left ?_ (by positivity))
  field_simp
  nlinarith [mul_nonneg hm ha.le]

theorem transfer {E : Type*} [NormedAddCommGroup E] {x y : E} {r M C : ℝ}
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ C) (hr : M + C < r) : ‖x + y‖ < r :=
  (norm_add_le _ _).trans_lt ((add_le_add hx hy).trans_lt hr)

end RotationRangeMode
