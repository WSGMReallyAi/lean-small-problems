module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import LeanSmallProblems.BlackHoles.RotationFloorReset

/-! # Integrable loss of speed at a moving contact
See notes/rotation-shoot.md for the radial hypotheses and analytic steps.
-/
@[expose] public section
noncomputable section
namespace RotationFloorThinTime
open Set Real Finset

/-- F measures remaining weighted length, J is the primitive of the
reciprocal-speed cost on the thin region. No uniform lower bound on F
at the right endpoint is used. -/
theorem weighted {F J f j : ℝ → ℝ} {a b C : ℝ}
    (lt : a < b) (cF : ContinuousOn F (Icc a b))
    (cJ : ContinuousOn J (Icc a b))
    (dF : ∀ t ∈ Ioo a b, HasDerivAt F (-f t) t)
    (dJ : ∀ t ∈ Ioo a b, HasDerivAt J (j t) t)
    (pos : ∀ t ∈ Ioo a b, 0 < F t)
    (bd : ∀ t ∈ Ioo a b, j t * √(F t) ≤ C * f t) (last : F b = 0) :
    J b - J a ≤ 2 * C * √(F a) := by
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope
    (fun x => J x + 2 * C * √(F x))
    (fun x => j x + 2 * C * (-f x / (2 * √(F x)))) lt
    (cJ.add (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn cF)))
    (fun x hx => (dJ x hx).add (((dF x hx).sqrt (pos x hx).ne').const_mul _))
  have l : j t + 2 * C * (-f t / (2 * √(F t))) ≤ 0 := by
    have p := sqrt_pos.mpr (pos t ht)
    field_simp
    linarith [bd t ht]
  rw [h, div_le_iff₀ (sub_pos.mpr lt), last, sqrt_zero] at l
  linarith

theorem integrand {μ p f c D : ℝ} (pm : 0 ≤ μ) (pp : 0 < p) (pf : 0 ≤ f)
    (pc : 0 < c) (bd : c * √D ≤ p) :
    (μ * f / p) * √D ≤ μ / c * f := by
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left bd (mul_nonneg pm pf)]

theorem weakRegion {v : ℝ} (pv : 0 < v) (uv : v ≤ 19 / 20) :
    1 ≤ 800 * ((v - 1) ^ 2 / (2 * v)) := by
  field_simp
  nlinarith

theorem goodRegion {v U Y V : ℝ} (hu : 9 / 10 ≤ U)
    (hv : 9 / 10 ≤ v) (hy : 0 ≤ Y) (uy : Y ≤ 11 / 10)
    (shell : V ^ 2 = U ^ 2 + (U * v) ^ 2) :
    1 / 5 ≤ V ^ 2 - Y ^ 2 := by
  have k : 81 / 100 ≤ U * v := by nlinarith
  nlinarith

end RotationFloorThinTime
