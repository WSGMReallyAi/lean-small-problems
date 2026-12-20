module
public import LeanSmallProblems.BlackHoles.RotationBridge
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Rescaling an analytic equation across a finite-order pole -/
@[expose] public section
noncomputable section
namespace RotationMotion
open Filter Topology RotationBridge

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Keep the parameters among the coordinates of X. The perturbation to
the identity is a product of two analytic terms vanishing at the origin. -/
theorem solve [CompleteSpace X] {e : X → ℝ} {B : X → X}
    (he : AnalyticAt ℝ e 0) (hb : AnalyticAt ℝ B 0) (he0 : e 0 = 0) (hb0 : B 0 = 0) :
    ∃ g : X → X, AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      ∀ᶠ y in 𝓝 (0 : X), g y + e (g y) • B (g y) = y := by
  let F := fun x => x + e x • B x
  have hr : Regular F 0 := by
    refine ⟨analyticAt_id.add (he.smul hb), ContinuousLinearEquiv.refl ℝ X, ?_⟩
    have hd := (hasFDerivAt_id (𝕜 := ℝ) (0 : X)).add
      (he.differentiableAt.hasFDerivAt.smul hb.differentiableAt.hasFDerivAt)
    rw [show F = id + e • B from rfl, hd.fderiv]
    ext x
    simp [he0, hb0]
  obtain ⟨g, ha, h0, _, h⟩ := inverse hr
  rw [show F 0 = 0 by simp [F, he0]] at ha h0 h
  exact ⟨g, ha, h0, h⟩

/-- Recover the original equation without dividing by the parameter,
even at its singular value. A is the linearization, C its regularized
right inverse, and N the rescaled nonlinear remainder. -/
theorem recover (A : X →L[ℝ] Y) (C : Y →L[ℝ] X) (m : ℕ) (e : ℝ)
    (w : X) (N a : Y) (hC : ∀ y, A (C y) = e ^ m • y)
    (hw : w + e • C (N - a) = 0) :
    A (e ^ (m + 1) • w) + e ^ (2 * m + 2) • N = e ^ (2 * m + 2) • a := by
  rw [map_smul, eq_neg_of_add_eq_zero_left hw, map_neg, map_smul, hC, smul_neg,
    smul_smul, smul_smul, show 2 * m + 2 = (m + 1) + 1 + m by omega,
    pow_add e (m+1+1) m, pow_add e (m+1) 1, pow_one, smul_sub]
  abel

omit [NormedSpace ℝ X] in
/-- A rescaled family for small (ε,a) gives solutions for every small
charge increment. X may include the chosen geometric parameter. -/
theorem selection (d : ℕ) (S : Y → X → Prop) (z : ℝ × Y → X)
    (hc : ContinuousAt z (0, 0))
    (hs : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : Y)), S (p.1 ^ d • p.2) (z p)) :
    ∃ g : Y → X, ContinuousAt g 0 ∧ g 0 = z (0, 0) ∧ ∀ᶠ q in 𝓝 (0 : Y), S q (g q) := by
  let e := fun q : Y => ‖q‖ ^ ((↑(d + 1 : ℕ) : ℝ)⁻¹)
  let a := fun q : Y => (e q ^ d)⁻¹ • q
  have he : Continuous e := continuous_norm.rpow_const (fun _ => Or.inr (by positivity))
  have he0 : e 0 = 0 := by
    dsimp [e]
    rw [norm_zero, Real.zero_rpow (by positivity : (↑(d+1 : ℕ) : ℝ)⁻¹ ≠ 0)]
  have hp (q : Y) : e q ^ (d + 1) = ‖q‖ :=
    Real.rpow_inv_natCast_pow (norm_nonneg q) (by omega)
  have hn (q : Y) (hq : q ≠ 0) : e q ≠ 0 := by
    intro hz
    apply hq
    exact norm_eq_zero.mp (by rw [← hp q, hz, zero_pow (by omega : d+1 ≠ 0)])
  have ha (q : Y) : ‖a q‖ = e q := by
    by_cases hq : q = 0
    · subst q; simp [a, he0]
    have he' : 0 ≤ e q := Real.rpow_nonneg (norm_nonneg _) _
    dsimp [a]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← hp q, pow_succ,
      ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero d (hn q hq)), one_mul]
  have ht : Tendsto e (𝓝 0) (𝓝 0) := he0 ▸ he.tendsto 0
  have hat : Tendsto a (𝓝 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [ha] using ht
  have h := ht.prodMk_nhds hat
  refine ⟨fun q => z (e q, a q), ?_, by simp [he0, a], ?_⟩
  · unfold ContinuousAt
    simp only [he0, show a 0 = 0 by simp [a]]
    exact hc.tendsto.comp h
  filter_upwards [h.eventually hs] with q hq
  have heq : e q ^ d • a q = q := by
    by_cases hz : q = 0
    · subst q; simp [a]
    exact smul_inv_smul₀ (pow_ne_zero d (hn q hz)) q
  change S (e q ^ d • a q) (z (e q, a q)) at hq
  rw [heq] at hq
  exact hq

end RotationMotion
