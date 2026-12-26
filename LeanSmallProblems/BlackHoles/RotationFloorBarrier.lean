module
public import LeanSmallProblems.BlackHoles.RotationFloorStair
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic

/-! # Variable-width exclusion on the last plateau
The scalar velocity is v, b = B', and D = 4 φ(T).
No curvature bound is needed on the descending ramp.
See notes/rotation-rate.md.
-/

@[expose] public section
noncomputable section
namespace RotationFloorBarrier
open Set Filter Topology Real

/-- Cancellation in (B v)² - D. -/
theorem defectDerivative {B v D : ℝ → ℝ} {x b g : ℝ}
    (bp : 0 < B x) (dB : HasDerivAt B b x)
    (dv : HasDerivAt v (g / (2 * B x ^ 2)) x)
    (dD : HasDerivAt D (g * v x) x) :
    HasDerivAt (fun t => (B t * v t) ^ 2 - D t) (2 * B x * b * v x ^ 2) x := by
  convert ((dB.mul dv).pow 2).sub dD using 1
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- A finite-radius bound from the *terminal* potential, using the full
remaining interval up to the horizon. -/
theorem terminalBound {B b v D g : ℝ → ℝ} {r A : ℝ}
    (bp : ∀ x ≥ r, 0 < B x) (pos : ∀ x ≥ r, 0 ≤ b x)
    (dB : ∀ x ≥ r, HasDerivAt B (b x) x)
    (dv : ∀ x ≥ r, HasDerivAt v (g x / (2 * B x ^ 2)) x)
    (dD : ∀ x ≥ r, HasDerivAt D (g x * v x) x)
    (halt : Tendsto (fun x => B x * v x) atTop (𝓝 0))
    (term : Tendsto D atTop (𝓝 A)) :
    (B r * v r) ^ 2 + A ≤ D r := by
  have d := fun x hx => defectDerivative (bp x hx) (dB x hx) (dv x hx) (dD x hx)
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici r)
    (f' := fun x => 2 * B x * b x * v x ^ 2)
    (fun x hx => (d x hx).continuousAt.continuousWithinAt)
    (fun x hx => (d x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => by
      have h := bp x (interior_subset hx)
      have k := pos x (interior_subset hx)
      positivity)
  have bound : (B r * v r) ^ 2 - D r ≤ (0 : ℝ) ^ 2 - A := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ((halt.pow 2).sub term)
    filter_upwards [eventually_ge_atTop r] with x hx
    exact mono (show r ∈ Ici r from le_rfl) hx hx
  linarith

theorem exitSpeed {B b : ℝ → ℝ} {l r v C h : ℝ} (hlr : l ≤ r)
    (bl : 0 < B l) (bp : ∀ x ∈ Icc l r, 0 < B x)
    (vpos : 0 < v) (cp : 0 < C) (init : C ≤ 2 * b l)
    (shell : (2 * b l) ^ 2 + (B l * v) ^ 2 = (h * B l) ^ 2 + C ^ 2)
    (db : ∀ x ∈ Icc l r, HasDerivAt b ((h ^ 2 - v ^ 2) * B x / 4) x)
    (dB : ∀ x ∈ Icc l r, HasDerivAt B (b x) x) :
    C * (v * (r - l) / 2) < B r * v := by
  have k : 0 ≤ h ^ 2 - v ^ 2 := by
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos bl)
    nlinarith only [shell, sq_le_sq' (by linarith : - (2 * b l) ≤ C) init]
  have mb := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc l r)
    (f' := fun x => (h ^ 2 - v ^ 2) * B x / 4)
    (fun x hx => (db x hx).continuousAt.continuousWithinAt)
    (fun x hx => (db x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => div_nonneg (mul_nonneg k (bp x (interior_subset hx)).le) (by norm_num))
  have d := fun x hx => (dB x hx).sub ((hasDerivAt_id' x).const_mul (C / 2))
  have lin := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc l r)
    (f' := fun x => b x - C / 2 * 1)
    (fun x hx => (d x hx).continuousAt.continuousWithinAt)
    (fun x hx => (d x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => by
      have hx' := (interior_subset hx : x ∈ Icc l r)
      linarith [mb (left_mem_Icc.mpr hlr) hx' hx'.1])
  have step : B l - C / 2 * l ≤ B r - C / 2 * r :=
    lin (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr) hlr
  nlinarith only [mul_le_mul_of_nonneg_right step vpos.le, mul_pos bl vpos]

/-- Width 2a suffices at square-root height ratio u, including equality. -/
theorem exclude {C P a u A : ℝ} (cp : 0 < C) (ap : 0 ≤ a)
    (width : 1 ≤ a ^ 2 + u ^ 2) (speed : C * a < P)
    (last : (C * u) ^ 2 ≤ A) (bound : P ^ 2 + A ≤ C ^ 2) : False := by
  nlinarith only [last, bound, sq_lt_sq' (by linarith [mul_nonneg cp.le ap] : -P < C * a)
    speed, mul_le_mul_of_nonneg_left width (sq_nonneg C)]

/-- At u = cos θ one can use a = sin θ and still retain room for a
strict descent after a sufficiently short smooth transition. -/
theorem smallWindow {θ : ℝ} (lo : 0 < θ) (hi : θ < π / 2) :
    1 ≤ sin θ ^ 2 + cos θ ^ 2 ∧
    ∃ δ > 0, cos θ + δ / 2 < cos (sin θ) ∧ δ < θ := by
  have p : cos θ < cos (sin θ) := strictAntiOn_cos
    ⟨(sin_pos_of_pos_of_lt_pi lo (by linarith)).le, by linarith [sin_lt lo]⟩
    ⟨lo.le, by linarith⟩ (sin_lt lo)
  refine ⟨(sin_sq_add_cos_sq θ).ge, min (θ / 2) (cos (sin θ) - cos θ), ?_, ?_, ?_⟩
  · exact lt_min (by linarith) (by linarith)
  · linarith [min_le_right (θ / 2) (cos (sin θ) - cos θ)]
  · linarith [min_le_left (θ / 2) (cos (sin θ) - cos θ)]

end RotationFloorBarrier
