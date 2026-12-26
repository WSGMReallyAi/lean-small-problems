module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import LeanSmallProblems.BlackHoles.RotationFloorReset

/-! # Crossing of the ideal exponential height and continuation
See notes/rotation-shoot.md for the radial hypotheses and analytic steps.
-/
@[expose] public section
noncomputable section
namespace RotationFloorTerminal
open Set Real Finset

/-- For the exponential profile, G = V² - Y² satisfies
G' = -V² + Y (sqrt G + 2 eta'). -/
theorem near {Y V r h c : ℝ} (pc : 0 < c) (l : c ≤ V)
    (lo : 0 ≤ Y) (hi : Y ≤ V) (pr : r ≤ c / 4) (ph : h ≤ c / 8) :
    -V ^ 2 + Y * (r + 2 * h) ≤ -(c ^ 2 / 2) := by
  nlinarith [mul_le_mul_of_nonneg_left (show r + 2 * h ≤ c / 2 by linarith) lo]

/-- The inverse square root is integrable up to the first touch.
The primitive J need only be defined strictly before that touch. -/
theorem bound {G J d : ℝ → ℝ} {a b c : ℝ} (lt : a < b) (_pc : 0 < c)
    (cg : ContinuousOn G (Icc a b)) (cj : ContinuousOn J (Icc a b))
    (pg : ∀ x ∈ Ioo a b, 0 < G x)
    (dg : ∀ x ∈ Ioo a b, HasDerivAt G (d x) x)
    (step : ∀ x ∈ Ioo a b, d x ≤ -c)
    (dj : ∀ x ∈ Ioo a b, HasDerivAt J (1 / √(G x)) x) :
    c * (J b - J a) ≤ 2 * √(G a) := by
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope
    (fun x => c * J x + 2 * √(G x))
    (fun x => c * (1 / √(G x)) + 2 * (d x / (2 * √(G x)))) lt
    ((continuousOn_const.mul cj).add
      (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn cg)))
    (fun t ht => ((dj t ht).const_mul c).add (((dg t ht).sqrt (pg t ht).ne').const_mul 2))
  have k : c * (1 / √(G x)) + 2 * (d x / (2 * √(G x))) ≤ 0 := by
    have := sqrt_pos.mpr (pg x hx)
    field_simp
    linarith [step x hx]
  rw [h, div_le_iff₀ (sub_pos.mpr lt)] at k
  linarith [sqrt_nonneg (G b)]

theorem endTest {D Y U V m : ℝ} (py : Y ≤ V) (pu : 0 ≤ U)
    (l : D ≤ Y - U + m) (loss : m ≤ D / 2) (low : V < D / 2) :
    False := by linarith

theorem trigger {f : ℝ → ℝ} {a b C : ℝ} (lt : a ≤ b)
    (cf : ContinuousOn f (Icc a b)) (start : f a < C)
    (strict : ∀ t ∈ Icc a b, f t = C → False) : f b < C := by
  by_contra! h
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc lt cf
    (show C ∈ Icc (f a) (f b) from ⟨start.le,h⟩)
  exact strict t ht he

end RotationFloorTerminal
