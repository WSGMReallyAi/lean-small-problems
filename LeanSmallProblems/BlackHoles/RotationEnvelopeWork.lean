module
public import LeanSmallProblems.BlackHoles.RotationWorkScale

/-! # Recovering signed work from energy comparisons at perturbed charges

The global minimum can have several minimizers. Neither an inverse Hessian
nor a differentiable selection of minimizers is used in the enclosures.
-/
@[expose] public section
noncomputable section
namespace RotationEnvelopeWork

/-- Changing only one charge by √(1+t) scales its two energies reciprocally.
If L is a lower bound at the changed charge and U bounds the original minimum,
this gives a certified lower bound on electric minus magnetic energy. -/
theorem lower {t m U L e b : ℝ} (ht : 0 < t) (hu : m ≤ U) (hb : b ≤ U)
    (hc : L ≤ m - e - b + (1 + t) * e + b / (1 + t)) :
    (L - U) / t - t * U / (1 + t) ≤ e - b := by
  have hd : 0 < 1 + t := by linarith
  have he : m - e - b + (1 + t) * e + b / (1 + t) =
      m + t * (e - b) + t ^ 2 * b / (1 + t) := by field_simp; ring
  rw [he] at hc
  rw [sub_le_iff_le_add, div_le_iff₀ ht]
  have ha := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (sq_nonneg t)) hd.le
  have hh : t * U / (1 + t) * t = t ^ 2 * U / (1 + t) := by ring
  rw [add_mul, hh]
  linarith

theorem bounds {t m U L R e b : ℝ} (ht : 0 < t) (hu : m ≤ U)
    (he : e ≤ U) (hb : b ≤ U)
    (hp : L ≤ m - e - b + (1 + t) * e + b / (1 + t))
    (hn : R ≤ m - e - b + e / (1 + t) + (1 + t) * b) :
    (L - U) / t - t * U / (1 + t) ≤ e - b ∧
    e - b ≤ (U - R) / t + t * U / (1 + t) := by
  refine ⟨lower ht hu hb hp, ?_⟩
  have h := lower (e := b) ht hu he (L := R) (by linarith)
  rw [show (U - R) / t = -((R - U) / t) by ring]
  linarith

/-- At a minimum a differentiable return path has zero derivative.
The charge insertion contributes 4 Q Φ, and undoing the charge scaling
contributes -2 E + 2 B. -/
theorem work {f : ℝ → ℝ} {e b Q Φ : ℝ}
    (hm : IsLocalMin f 0) (hd : HasDerivAt f (4 * Q * Φ - 2 * e + 2 * b) 0) :
    e - b = 2 * Q * Φ := by
  linarith [hm.hasDerivAt_eq_zero hd]

theorem value {h M E u : ℝ} (hh : 0 < h)
    (hrod : 4 * M = 2 * h + E + h * u) :
    2 * (M / (h/2)) - 2 - u = E / h := by
  field_simp
  linarith

/-- Two minimizers with different work force incompatible slopes at a point. -/
theorem split {f b₁ b₂ : ℝ → ℝ} {d d₁ d₂ : ℝ}
    (hf : HasDerivAt f d 0) (h₁ : HasDerivAt b₁ d₁ 0) (h₂ : HasDerivAt b₂ d₂ 0)
    (m₁ : IsLocalMin (fun t => b₁ t - f t) 0)
    (m₂ : IsLocalMin (fun t => b₂ t - f t) 0) : d₁ = d₂ := by
  linarith [m₁.hasDerivAt_eq_zero (h₁.sub hf), m₂.hasDerivAt_eq_zero (h₂.sub hf)]

end RotationEnvelopeWork
