module
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import LeanSmallProblems.BlackHoles.RotationVacuumInverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # A common zero-mode test for radial equations on the exterior -/
@[expose] public section
noncomputable section
namespace RotationVacuumGauge
open Set Filter Topology

theorem growth {E Z : ℝ → ℝ} {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hZ : MonotoneOn Z (Ioi 1)) (hn : ∀ r > 1, 0 ≤ Z r)
    (hd : ∀ r > 1, DifferentiableAt ℝ E r)
    (hg : ∀ r > 2, c * Z r * r ^ (b - 1) ≤ deriv E r)
    (ht : Tendsto (fun r => E r / r ^ b) atTop (𝓝 0)) :
    ∀ s > 1, Z s = 0 := by
  intro s hs
  by_contra hz
  have hp := lt_of_le_of_ne (hn s hs) (Ne.symm hz)
  let k := c * Z s / b
  have hk : 0 < k := by unfold k; positivity
  let R := max s 2
  let G := fun r => E r - k * r ^ b
  have hR : 1 < R := hs.trans_le (le_max_left ..)
  have hD (r : ℝ) (hr : R ≤ r) :
      HasDerivAt G (deriv E r - k * (b * r ^ (b - 1))) r := by
    have h := hR.trans_le hr
    exact (hd r h).hasDerivAt.sub
      ((Real.hasDerivAt_rpow_const (Or.inl (show r ≠ 0 by linarith))).const_mul k)
  have hm : MonotoneOn G (Ici R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici R)
    · exact fun r hr => (hD r hr).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun r hr => (hD r (le_of_lt hr)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro r hr
      change R < r at hr
      rw [(hD r hr.le).deriv, sub_nonneg, ← mul_assoc,
        show k * b = c * Z s from div_mul_cancel₀ _ hb.ne']
      exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hZ hs (hR.trans hr) ((le_max_left ..).trans hr.le)) hc.le)
        (Real.rpow_nonneg (by linarith) _)) (hg r ((le_max_right ..).trans_lt hr))
  have hlim : Tendsto (fun r => G R / r ^ b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hb)
  have hle : (0:ℝ) ≤ 0 - k := by
    apply le_of_tendsto_of_tendsto hlim (ht.sub_const k)
    filter_upwards [eventually_ge_atTop R] with r hr
    have hrp : 0 < r := by linarith
    have hh := div_le_div_of_nonneg_right (hm (self_mem_Ici) hr hr) (Real.rpow_nonneg hrp.le b)
    change G R / r ^ b ≤ E r / r ^ b - k
    simpa only [G, sub_div, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hrp b).ne'] using hh
  linarith

/-- B = P u' is the flux. The limit is required only after division by r^b. -/
theorem radial_zero {u B P Q : ℝ → ℝ} {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hp : ∀ r > 1, 0 < P r) (hq : ∀ r > 1, 0 ≤ Q r)
    (hl : ∀ r > 2, c * r ^ (b - 1) ≤ Q r)
    (hu : ∀ r > 1, HasDerivAt u (B r / P r) r)
    (hB : ∀ r > 1, HasDerivAt B (Q r * u r) r)
    (h0 : ContinuousOn (fun r => B r * u r) (Ici 1)) (he : B 1 * u 1 = 0)
    (ht : Tendsto (fun r => B r * u r / r ^ b) atTop (𝓝 0)) :
    ∀ s > 1, u s = 0 := by
  let E := fun r => B r * u r
  have hD (r : ℝ) (hr : 1 < r) := (hB r hr).mul (hu r hr)
  have hlow (r : ℝ) (hr : 1 < r) : Q r * u r ^ 2 ≤ deriv E r := by
    rw [show deriv E r = _ from (hD r hr).deriv]
    have h := div_nonneg (sq_nonneg (B r)) (hp r hr).le
    rw [← mul_div_assoc, ← sq]
    linarith
  have hm : MonotoneOn E (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) h0
    · rw [interior_Ici]
      exact fun r hr => (hD r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      exact fun r hr => (mul_nonneg (hq r hr) (sq_nonneg _)).trans (hlow r hr)
  have hZ : MonotoneOn (fun r => u r ^ 2) (Ioi 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun r hr => ((hu r hr).pow 2).continuousAt.continuousWithinAt
    · rw [isOpen_Ioi.interior_eq]
      exact fun r hr => ((hu r hr).pow 2).differentiableAt.differentiableWithinAt
    · rw [isOpen_Ioi.interior_eq]
      intro r hr
      have h : 0 ≤ B r * u r := by
        exact he.ge.trans (hm self_mem_Ici (le_of_lt hr) (le_of_lt hr))
      change 0 ≤ deriv (u ^ 2) r
      rw [((hu r hr).pow 2).deriv]
      norm_num
      rw [← mul_div_assoc]
      exact div_nonneg (by linarith) (hp r hr).le
  have hg (r : ℝ) (hr : 2 < r) : c * u r ^ 2 * r ^ (b - 1) ≤ deriv E r := by
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (hl r hr) (sq_nonneg _)).trans (hlow r (by linarith))
  intro s hs
  exact sq_eq_zero_iff.mp (growth hb hc hZ (fun _ _ => sq_nonneg _)
    (fun r hr => (hD r hr).differentiableAt) hg ht s hs)

theorem scalar_gap {a l f : ℝ} (ha : 1 ≤ a) (hl : 2 ≤ l) (hf : 0 ≤ f) :
    4 ≤ l * (l + a) - 2 * a + (a - 1) * f := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) hf]

theorem fixed_period {a u du m : ℝ} (ha : 0 < a)
    (h0 : a * u + m = 0)
    (h1 : a * du - a * (a + 1) * u - a * m = a * du) :
    u = 0 ∧ m = 0 := by
  have h : a * u = 0 := by linarith [congrArg (a * ·) h0]
  exact ⟨(mul_eq_zero.mp h).resolve_left ha.ne', by linarith⟩

end RotationVacuumGauge
