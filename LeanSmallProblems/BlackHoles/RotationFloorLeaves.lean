module
public import Mathlib.Tactic

/-! # Comparison on nonround leaves
r = 1 - v₂/v₁ where v = R - m. At a spatial maximum the angular
diffusion difference is nonpositive. The maximum principle below
uses only the contact inequality, so the compact angular space is
arbitrary. No radial symmetry of the contact coefficients is used.
-/
@[expose] public section
noncomputable section
namespace RotationFloorLeaves
open Real Set Filter Topology

theorem contact {u v U V c B L K l : ℝ}
    (pu : 0 < u) (order : v ≤ u)
    (du : U = B - c * u - L) (dv : V = B - c * v - K)
    (diffusion : K ≤ L) (lower : l ≤ c + U / u) :
    (v * U - u * V) / u ^ 2 + l * (1 - v / u) ≤ 0 := by
  have h := mul_le_mul_of_nonneg_right lower (sub_nonneg.mpr order)
  field_simp at h ⊢
  rw [du, dv] at *
  nlinarith only [h, mul_le_mul_of_nonneg_left diffusion pu.le]

theorem derivative {u v W : ℝ → ℝ} {x U V l : ℝ}
    (pu : 0 < u x) (du : HasDerivAt u U x) (dv : HasDerivAt v V x)
    (dw : HasDerivAt W l x)
    (bound : (v x * U - u x * V) / u x ^ 2 + l * (1 - v x / u x) ≤ 0) :
    ∃ d ≤ 0, HasDerivAt (fun y => exp (W y) * (1 - v y / u y)) d x := by
  refine ⟨_, ?_, dw.exp.mul ((dv.div du pu.ne').const_sub 1)⟩
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos (exp_pos (W x)).le bound,
    show (v x * U - u x * V) / u x ^ 2 * exp (W x) =
      -((V * u x - v x * U) / u x ^ 2) * exp (W x) by ring]

theorem leftMaximum {f : ℝ → ℝ} {a x d : ℝ} (ax : a < x)
    (df : HasDerivAt f d x) (hi : ∀ y ∈ Ico a x, f y ≤ f x) :
    0 ≤ d := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp df).1
  filter_upwards [Ico_mem_nhdsLT ax] with y hy
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hi y hy)) (sub_nonpos.mpr hy.2.le)

/-- A moving maximum may change its angular location. No derivative
of the maximizing location is needed. -/
theorem maximum {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {a b M : ℝ} {f : ℝ × X → ℝ} (ab : a < b) (pm : 0 ≤ M)
    (cont : ContinuousOn f (Icc a b ×ˢ univ))
    (initial : ∀ z, f (a, z) ≤ M)
    (localBound : ∀ x ∈ Ioc a b, ∀ z, 0 < f (x, z) → (∀ w, f (x, w) ≤ f (x, z)) →
      ∃ d ≤ 0, HasDerivAt (fun y => f (y, z)) d x) :
    ∀ z, f (b, z) ≤ M := by
  intro z
  by_contra! bad
  let ε := (f (b, z) - M) / (2 * (b - a))
  have pe : 0 < ε := div_pos (by linarith) (by linarith)
  let g := fun p : ℝ × X => f p - ε * (p.1 - a)
  have endpt : M < g (b, z) := by
    dsimp [g, ε]
    field_simp
    nlinarith [mul_pos (sub_pos.mpr bad) (sub_pos.mpr ab)]
  have hz : (b, z) ∈ Icc a b ×ˢ (univ : Set X) :=
    ⟨right_mem_Icc.mpr ab.le, mem_univ _⟩
  have cg : ContinuousOn g (Icc a b ×ˢ univ) :=
    cont.sub (continuousOn_const.mul (continuous_fst.continuousOn.sub continuousOn_const))
  obtain ⟨⟨x, w⟩, hx, hi⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
    ⟨(b, z), hz⟩ cg
  have hx' : x ∈ Icc a b := hx.1
  have t : M < f (x, w) - ε * (x - a) := endpt.trans_le (hi hz)
  have ax : a < x := hx'.1.lt_of_ne (by rintro rfl; linarith [initial w])
  have pos : 0 < f (x, w) := by nlinarith
  obtain ⟨d, nd, df⟩ := localBound x ⟨ax, hx'.2⟩ w pos (by
    intro u
    have h := hi (show (x, u) ∈ Icc a b ×ˢ (univ : Set X) from ⟨hx', mem_univ _⟩)
    exact (sub_le_sub_iff_right _).mp h)
  have k := leftMaximum (f := fun y => g (y, w)) ax
    (df.sub (((hasDerivAt_id' x).sub_const a).const_mul ε)) (by
      intro y hy
      exact hi (show (y, w) ∈ Icc a b ×ˢ (univ : Set X) from
        ⟨⟨hy.1, hy.2.le.trans hx'.2⟩, mem_univ _⟩))
  linarith

end RotationFloorLeaves
