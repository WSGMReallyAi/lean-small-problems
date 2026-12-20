module
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic

/-! # A bounded component cannot carry a nonzero limiting simple-root flux -/
@[expose] public section
noncomputable section
namespace RotationFloorInner
open Set Filter Topology

theorem noLog {f d : ℝ → ℝ} {B c : ℝ} (hc : 0 < c)
    (hf : ∀ᶠ x in 𝓝[>] (0 : ℝ), HasDerivAt f (d x) x ∧ -B ≤ f x ∧ c ≤ x * d x) :
    False := by
  obtain ⟨b,hb,hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hf
  have h (x : ℝ) (hx : x ∈ Ioc 0 b) :
      HasDerivAt (fun u => f u - c * Real.log u) (d x - c * x⁻¹) x :=
    (hsub hx).1.sub ((Real.hasDerivAt_log hx.1.ne').const_mul c)
  have hm : MonotoneOn (fun u => f u - c * Real.log u) (Ioc 0 b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => d x - c * x⁻¹)
      (convex_Ioc _ _) (fun x hx => (h x hx).continuousAt.continuousWithinAt)
      (fun x hx => (h x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    have hx' : x ∈ Ioc 0 b := interior_subset hx
    rw [sub_nonneg, ← div_eq_mul_inv, div_le_iff₀ hx'.1]
    linarith [(hsub hx').2.2]
  have ht := Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_lt_atBot ((-B - (f b - c * Real.log b)) / c))
  obtain ⟨x,hx,hl⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hb)).and ht).exists
  have hl' := (lt_div_iff₀ hc).mp hl
  have hm' := hm hx (right_mem_Ioc.mpr hb) hx.2
  change f x - c * Real.log x ≤ f b - c * Real.log b at hm'
  linarith [(hsub hx).2.1]

theorem boundedResidue {f d : ℝ → ℝ} {B L : ℝ}
    (hf : ∀ᶠ x in 𝓝[>] (0 : ℝ), HasDerivAt f (d x) x ∧ |f x| ≤ B)
    (ht : Tendsto (fun x => x * d x) (𝓝[>] (0 : ℝ)) (𝓝 L)) : L = 0 := by
  by_contra hn
  have hp : 0 < L * L / 2 := by nlinarith [sq_pos_of_ne_zero hn]
  apply noLog (f := fun x => L * f x) (d := fun x => L * d x) (B := |L| * B) hp
  filter_upwards [hf, (ht.const_mul L).eventually (lt_mem_nhds (by linarith :
    L * L / 2 < L * L))] with x h hx
  refine ⟨h.1.const_mul L, ?_, ?_⟩
  · have hle : |L * f x| ≤ |L| * B := by rw [abs_mul]; gcongr; exact h.2
    exact (abs_le.mp hle).1
  · change L * L / 2 < L * (x * d x) at hx
    linarith

theorem zeroFlux {f d : ℝ → ℝ} {B h L : ℝ} (hh : 0 < h)
    (hf : ∀ᶠ x in 𝓝[>] (0 : ℝ), HasDerivAt f (d x) x ∧ |f x| ≤ B)
    (ht : Tendsto (fun x => x * (x - h) * d x) (𝓝[>] (0 : ℝ)) (𝓝 L)) : L = 0 := by
  have tx : Tendsto (fun x : ℝ => x - h) (𝓝[>] 0) (𝓝 (0 - h)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.sub_const h)
  have hd := ht.div tx (by linarith)
  have he : Tendsto (fun x => x * d x) (𝓝[>] (0 : ℝ)) (𝓝 (L / (0 - h))) := by
    apply hd.congr'
    filter_upwards [Ioo_mem_nhdsGT hh] with x hx
    change x * (x - h) * d x / (x - h) = x * d x
    have hne : x - h ≠ 0 := by linarith [hx.2]
    field_simp
  exact (div_eq_zero_iff.mp (boundedResidue hf he)).resolve_right (by linarith)

end RotationFloorInner
