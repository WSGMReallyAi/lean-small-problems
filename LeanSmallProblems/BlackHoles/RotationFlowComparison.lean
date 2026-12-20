module
public import LeanSmallProblems.BlackHoles.RotationGlobalInverse
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Comparison of two trajectories for the same convex potential -/
@[expose] public section
noncomputable section
namespace RotationFlowComparison
open Set Filter Topology
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {D P A : ℝ → H}

/-- The distance from the initial point divided by time is nondecreasing.
The weighted expression avoids differentiating the norm at zero. -/
theorem ratio (hd : ∀ t, 0 ≤ t → HasDerivAt D (P t) t)
    (hp : ∀ t, 0 ≤ t → HasDerivAt P (A t) t)
    (ha : ∀ t, 0 ≤ t → 0 ≤ ⟪D t, A t⟫) (hz : D 0 = 0) :
    MonotoneOn (fun t => ‖D t‖ ^ 2 / t ^ 2) (Ioi (0 : ℝ)) := by
  let B := fun t => ⟪D t, P t⟫ - ⟪D t, D t⟫ / t
  have hb (t : ℝ) (ht : 0 < t) :
      HasDerivAt B (‖P t - t⁻¹ • D t‖ ^ 2 + ⟪D t, A t⟫) t := by
    have h := ((hd t ht.le).inner ℝ (hp t ht.le)).sub
      (((hd t ht.le).inner ℝ (hd t ht.le)).div (hasDerivAt_id' t) ht.ne')
    convert h using 1
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (D t) (P t)]
    field_simp
    ring
  have hm : MonotoneOn B (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
      (fun t ht => (hb t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hb t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht' : 0 < t := interior_subset ht
    rw [(hb t ht').deriv]
    exact add_nonneg (sq_nonneg _) (ha t ht'.le)
  have hl : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    have h := (hd 0 le_rfl).tendsto_slope_zero_right
    simp only [zero_add, hz, sub_zero] at h
    have h' : Tendsto D (𝓝[>] 0) (𝓝 (D 0)) :=
      (hd 0 le_rfl).continuousAt.continuousWithinAt
    have h'' : Tendsto P (𝓝[>] 0) (𝓝 (P 0)) :=
      (hp 0 le_rfl).continuousAt.continuousWithinAt
    simpa only [hz, inner_zero_left, inner_zero_right, sub_zero, real_inner_smul_left,
      div_eq_inv_mul, B]
      using (h'.inner (𝕜 := ℝ) h'').sub (h.inner (𝕜 := ℝ) h')
  have he (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun x => ‖D x‖ ^ 2 / x ^ 2) (2 * B t / t ^ 2) t := by
    simp_rw [← real_inner_self_eq_norm_sq]
    have h := ((hd t ht.le).inner ℝ (hd t ht.le)).div ((hasDerivAt_id' t).pow 2)
      (pow_ne_zero _ ht.ne')
    convert h using 1
    simp only [B, Pi.pow_apply]
    rw [real_inner_comm (D t) (P t)]
    field_simp
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    (fun t ht => (he t ht).continuousAt.continuousWithinAt)
    (fun t ht => (he t (interior_subset ht)).differentiableAt.differentiableWithinAt)
  intro t ht
  have ht' : 0 < t := interior_subset ht
  have hb' : 0 ≤ B t := by
    apply le_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht')] with x hx hxt
    exact hm hx ht' (le_of_lt hxt)
  rw [(he t ht').deriv]
  positivity

theorem slope_bound (hd : ∀ t, 0 ≤ t → HasDerivAt D (P t) t)
    (hp : ∀ t, 0 ≤ t → HasDerivAt P (A t) t)
    (ha : ∀ t, 0 ≤ t → 0 ≤ ⟪D t, A t⟫) (hz : D 0 = 0)
    {v : H} (hv : Tendsto (fun t => t⁻¹ • D t) atTop (𝓝 v)) :
    ‖P 0‖ ≤ ‖v‖ := by
  have h := (hd 0 le_rfl).tendsto_slope_zero_right
  simp only [zero_add, hz, sub_zero] at h
  apply le_of_tendsto h.norm
  filter_upwards [self_mem_nhdsWithin] with x hx
  apply ge_of_tendsto hv.norm
  filter_upwards [eventually_ge_atTop x] with y hy
  have ht := ratio hd hp ha hz hx (lt_of_lt_of_le hx hy) hy
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simpa only [norm_smul, norm_inv, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs, div_eq_mul_inv,
    mul_comm] using ht

/-- Sufficient for uniqueness of the radial parameter above the common mass threshold. -/
theorem mass_order {l r m n K u v : ℝ}
    (h : l < r) (hn : 0 ≤ n) (hu : 0 ≤ u) (hv : v ≤ u + (r - l))
    (hl : m ^ 2 + u ^ 2 = l ^ 2 + K) (hr : n ^ 2 + v ^ 2 = r ^ 2 + K)
    (hm : K < m ^ 2) (hp : 0 ≤ l) (hz : 0 ≤ v) : m < n := by
  have h1 : u < l := by nlinarith
  have h2 : v ^ 2 ≤ (u + (r - l)) ^ 2 := by gcongr
  nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h)]

end RotationFlowComparison
