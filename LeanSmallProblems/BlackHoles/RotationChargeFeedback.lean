module
public import LeanSmallProblems.BlackHoles.RotationGramMass
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Second-order mass, transverse potentials and scalar charge -/
@[expose] public section
noncomputable section
namespace RotationChargeFeedback
open Filter Topology
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Fixed-area first law on a coupling ray, with the azimuthal integral removed. -/
theorem mass_coeff {grad : ℝ → H} {p : H} {m : ℝ → ℝ} {c : ℝ}
    (h0 : grad 0 = 0) (hm : m 0 = 0)
    (hg : HasDerivAt grad p 0) (hc : HasDerivAt m (2 * c) 0)
    (hr : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 8 * t * m t = -‖grad t‖ ^ 2) :
    c = -‖p‖ ^ 2 / 16 := by
  have hv := hg.tendsto_slope_zero
  have hd := hc.tendsto_slope_zero
  simp only [zero_add, h0, hm, sub_zero, smul_eq_mul] at hv hd
  have he : Tendsto (fun t => -(‖t⁻¹ • grad t‖ ^ 2) / 8) (𝓝[≠] (0 : ℝ))
      (𝓝 (2 * c)) := by
    apply hd.congr'
    filter_upwards [hr, self_mem_nhdsWithin] with t ht hn
    have ht' : t ≠ 0 := hn
    rw [norm_smul, norm_inv, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs]
    field_simp
    linarith
  have hi := tendsto_nhds_unique he ((hv.norm.pow 2).neg.div_const 8)
  linarith

def response (q beta E E' b : ℝ) := -q * (2 * beta * E + b * E') / 8

/-- The charge direction changes B by 2 q a and total charge squared by 2 q. -/
theorem potential {B : ℝ → H} {a : H} {e E : ℝ → ℝ} {q u : ℝ}
    (hb : HasDerivAt B ((2 * q) • a) 0) (he : HasDerivAt e (2 * q) 0)
    (hh : HasDerivAt E u (e 0)) :
    HasDerivAt (fun t => -‖B t‖ ^ 2 * E (e t) / 16)
      (response q ⟪a, B 0⟫ (E (e 0)) u (‖B 0‖ ^ 2)) 0 := by
  have h := (((hb.inner ℝ hb).neg).mul (hh.comp 0 he)).div_const 16
  simp only [real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm a (B 0)] at h
  convert h using 1 <;> try rfl
  simp only [response, Pi.neg_apply, Function.comp_apply]
  ring

theorem split {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (u v E D b : ℝ) :
    response p u E D b / p - response q v E D b / q = -(u - v) * E / 4 := by
  unfold response
  field_simp
  ring

theorem split_bounds {lo hi E u v : ℝ} (hl : lo ≤ E) (hh : E ≤ hi) (hu : v ≤ u) :
    -(u - v) * hi / 4 ≤ -(u - v) * E / 4 ∧ -(u - v) * E / 4 ≤ -(u - v) * lo / 4 := by
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl),
    mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hh)]

theorem transverse {I : Type*} [Fintype I] (q beta h : I → ℝ) (E D b : ℝ)
    (ho : ∑ i, q i ^ 2 * h i = 0) :
    -2 * (∑ i, q i * h i * response (q i) (beta i) E D b) =
      E / 2 * ∑ i, q i ^ 2 * h i * beta i := by
  calc
    _ = E / 2 * (∑ i, q i ^ 2 * h i * beta i) + b * D / 4 * (∑ i, q i ^ 2 * h i) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold response
      ring
    _ = _ := by rw [ho, mul_zero, add_zero]

end RotationChargeFeedback
