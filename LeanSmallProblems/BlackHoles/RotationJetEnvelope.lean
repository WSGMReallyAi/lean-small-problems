module
public import LeanSmallProblems.BlackHoles.RotationJetViscosity

/-! # From locally uniform quadratic support to the Hamilton-Jacobi equation -/
@[expose] public section
noncomputable section
namespace RotationJetEnvelope
open Set Filter Topology RotationJetViscosity
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Data (w φ : E → ℝ) (P : E → Set E) : Prop where
  continuous : Continuous w
  compact : ∀ x, IsCompact (P x)
  nonempty : ∀ x, (P x).Nonempty
  upper : ∀ x U, IsOpen U → P x ⊆ U → ∀ᶠ y in 𝓝 x, P y ⊆ U
  shell : ∀ x p, p ∈ P x → w x ^ 2 + 4 * ‖p‖ ^ 2 = 4 * φ x
  quad : ∀ x, ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∀ p ∈ P x, ∀ q ∈ P y,
    ⟪q,y-x⟫ - C * ‖y-x‖ ^ 2 ≤ w y - w x ∧
    w y - w x ≤ ⟪p,y-x⟫ + C * ‖y-x‖ ^ 2

variable {w φ : E → ℝ} {P : E → Set E}

theorem touch (h : Data w φ P) (x p : E) (hp : p ∈ P x) : Upper w x p := by
  obtain ⟨C,hC⟩ := h.quad x
  refine ⟨fun y => ⟪p,y⟫ + C * ‖y - x‖ ^ 2, ?_, ?_⟩
  · have hd := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x).norm_sq.const_mul C
    simpa [Pi.add_def] using ((innerSL ℝ p).hasFDerivAt (x := x)).add hd
  · change ∀ᶠ y in 𝓝 x, w y - (⟪p,y⟫ + C * ‖y - x‖ ^ 2) ≤
        w x - (⟪p,x⟫ + C * ‖x - x‖ ^ 2)
    filter_upwards [hC] with y hy
    obtain ⟨q,hq⟩ := h.nonempty y
    have hu := (hy p hp q hq).2
    rw [inner_sub_right] at hu
    simp only [sub_self, norm_zero]
    linarith

theorem envelope (h : Data w φ P) (x : E) : Envelope w φ x (P x) := by
  refine ⟨h.shell x, fun v => ?_⟩
  obtain ⟨p,hp,hm⟩ := (h.compact x).exists_isMinOn (h.nonempty x)
    (show ContinuousOn (fun z : E => ⟪z,v⟫) (P x) by fun_prop)
  have hi : ∀ q ∈ P x, ⟪p,v⟫ ≤ ⟪q,v⟫ := fun _ hq => hm hq
  refine ⟨p,hp,hi,?_⟩
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi (0 : ℝ))]
  obtain ⟨C,hC⟩ := h.quad x
  have hr : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    have hh : ContinuousAt (fun t : ℝ => x + t • v) 0 := by fun_prop
    simpa using hh.continuousWithinAt (s := Ioi 0) |>.tendsto
  have small (a : ℝ) (ha : 0 < a) : ∀ᶠ t in 𝓝[>] (0 : ℝ), C * t * ‖v‖ ^ 2 < a := by
    have hc : ContinuousAt (fun t : ℝ => C * t * ‖v‖ ^ 2) 0 := by fun_prop
    exact (hc.continuousWithinAt.tendsto.eventually (eventually_lt_nhds (by simpa)))
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let b := (a + ⟪p,v⟫) / 2
    have hab : a < b := by unfold b; linarith
    have hbp : b < ⟪p,v⟫ := by unfold b; linarith
    have hn := h.upper x {z | b < ⟪z,v⟫} (isOpen_lt continuous_const (by fun_prop))
      (fun z hz => hbp.trans_le (hi z hz))
    filter_upwards [hr.eventually hn,hr.eventually hC,small _ (sub_pos.mpr hab),
      self_mem_nhdsWithin] with t ht hq hc ht₀
    have ht' : 0 < t := ht₀
    obtain ⟨q,hq'⟩ := h.nonempty (x + t • v)
    have hl := (hq p hp q hq').1
    have hu : b < ⟪q,v⟫ := ht hq'
    rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs] at hl
    rw [slope_def_field, zero_smul, add_zero, sub_zero, lt_div_iff₀ ht']
    linarith [mul_lt_mul_of_pos_left hc ht', mul_lt_mul_of_pos_left hu ht']
  · intro a ha
    filter_upwards [hr.eventually hC,small _ (sub_pos.mpr ha),
      self_mem_nhdsWithin] with t hq hc ht₀
    have ht' : 0 < t := ht₀
    obtain ⟨q,hq'⟩ := h.nonempty (x + t • v)
    have hu := (hq p hp q hq').2
    rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs] at hu
    rw [slope_def_field, zero_smul, add_zero, sub_zero, div_lt_iff₀ ht']
    linarith [mul_lt_mul_of_pos_left hc ht']

theorem solve (h : Data w φ P) : Solves w φ :=
  viscosity h.continuous P (envelope h)

theorem exact_slopes (h : Data w φ P) (x g : E) :
    g ∈ P x ↔ Upper w x g ∧ w x ^ 2 + 4 * ‖g‖ ^ 2 = 4 * φ x :=
  recover (envelope h x) (touch h x)

end RotationJetEnvelope
