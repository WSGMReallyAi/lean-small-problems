module
public import LeanSmallProblems.BlackHoles.RotationModes
public import LeanSmallProblems.BlackHoles.RotationCoupling

/-! # Triviality of the regular decaying linearized kernel at a vacuum Kerr solution

The first two identities are the separate contributions of a single
weighted derivative direction to one half of the Laplacian of the square
norm. The radial flux proof uses only the horizon limit and the decay
of the angular mean. See notes/rotation-kerr-branch.md for the PDE inputs.
-/
@[expose] public section
noncomputable section
namespace RotationJacobi
open Set Filter Topology MeasureTheory RotationCoupling RotationConvergence

def vacuum (p q v w dv dw : ℝ) :=
  dv ^ 2 + dw ^ 2 + v * (-2 * q * (dw + w * p - v * q)) +
    w * ((p ^ 2 + q ^ 2) * w + 2 * q * dv)

def maxwell (p q e b de db : ℝ) :=
  de ^ 2 + db ^ 2 + e * ((p ^ 2 / 4 + q ^ 2 / 2) * e + q * (db + p * b / 2)) +
    b * ((p ^ 2 / 4 + q ^ 2 / 2) * b - q * (de + p * e / 2))

theorem vacuum_squares (p q v w dv dw : ℝ) :
    vacuum p q v w dv dw =
      (dv + w * q) ^ 2 + (dw - v * q) ^ 2 + (w * p - v * q) ^ 2 := by
  unfold vacuum
  ring

theorem maxwell_squares (p q e b de db : ℝ) :
    maxwell p q e b de db =
      (de - b * q / 2) ^ 2 + (db + e * q / 2) ^ 2 +
      (p ^ 2 + q ^ 2) / 4 * (e ^ 2 + b ^ 2) := by
  unfold maxwell
  ring

structure Values (ι κ : Type*) where
  v : ℝ
  w : ℝ
  e : ι → ℝ
  b : ι → ℝ
  u : κ → ℝ

structure Direction (ι κ : Type*) extends Values ι κ where
  p : ℝ
  q : ℝ

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def size (f : Values ι κ) :=
  f.v ^ 2 + f.w ^ 2 + 4 * (∑ i, (f.e i ^ 2 + f.b i ^ 2)) + ∑ k, f.u k ^ 2

def density (f : Values ι κ) (g : Direction ι κ) :=
  vacuum g.p g.q f.v f.w g.v g.w +
    4 * (∑ i, maxwell g.p g.q (f.e i) (f.b i) (g.e i) (g.b i)) + ∑ k, g.u k ^ 2

theorem density_nonneg (f : Values ι κ) (g : Direction ι κ) : 0 ≤ density f g := by
  unfold density
  simp only [vacuum_squares, maxwell_squares]
  positivity

def Zero (f : Values ι κ) : Prop :=
  f.v = 0 ∧ f.w = 0 ∧ (∀ i, f.e i = 0 ∧ f.b i = 0) ∧ ∀ k, f.u k = 0

theorem size_zero (f : Values ι κ) (h : size f ≤ 0) : Zero f := by
  unfold size at h
  have hm : 0 ≤ ∑ i, (f.e i ^ 2 + f.b i ^ 2) := by positivity
  have hu : 0 ≤ ∑ k, f.u k ^ 2 := by positivity
  refine ⟨by nlinarith [sq_nonneg f.w], by nlinarith [sq_nonneg f.v], ?_, ?_⟩
  · intro i
    have hi := Finset.single_le_sum (f := fun i => f.e i ^ 2 + f.b i ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ i)
    constructor <;> nlinarith [sq_nonneg f.v, sq_nonneg f.w, sq_nonneg (f.e i), sq_nonneg (f.b i)]
  · intro k
    have hk := Finset.single_le_sum (f := fun k => f.u k ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ k)
    nlinarith [sq_nonneg f.v, sq_nonneg f.w]

/-- One-sided end conditions suffice. No flux estimate at infinity is needed. -/
theorem radial {h : ℝ} {m F D H : ℝ → ℝ}
    (hp : ∀ r, h < r → 0 < D r)
    (dm : ∀ r, h < r → HasDerivAt m (F r / D r) r)
    (dF : ∀ r, h < r → HasDerivAt F (H r) r)
    (hH : ∀ r, h < r → 0 ≤ H r)
    (hF : Tendsto F (𝓝[>] h) (𝓝 0)) (hm : Tendsto m atTop (𝓝 0)) :
    ∀ r, h < r → m r ≤ 0 := by
  have fmono : MonotoneOn F (Ioi h) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := H) (convex_Ioi h)
      (fun r hr => (dF r hr).continuousAt.continuousWithinAt)
    · rw [interior_Ioi]; exact fun r hr => (dF r hr).hasDerivWithinAt
    · rw [interior_Ioi]; exact hH
  have fpos (r : ℝ) (hr : h < r) : 0 ≤ F r := by
    apply le_of_tendsto hF
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs
    exact fmono hs.1 hr hs.2.le
  have mmono : MonotoneOn m (Ioi h) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun r => F r / D r) (convex_Ioi h)
      (fun r hr => (dm r hr).continuousAt.continuousWithinAt)
    · rw [interior_Ioi]; exact fun r hr => (dm r hr).hasDerivWithinAt
    · rw [interior_Ioi]; exact fun r hr => div_nonneg (fpos r hr) (hp r hr).le
  intro r hr
  apply ge_of_tendsto hm
  filter_upwards [eventually_gt_atTop r] with s hs
  exact mmono hr (hr.trans hs) hs.le

abbrev Profile (ι κ : Type*) := ℝ → ℝ → Values ι κ

def mass (f : Profile ι κ) (r : ℝ) := ∫ y in (-1 : ℝ)..1, size (f r y)

def total (f : Profile ι κ) (d : ℝ → ℝ → Fin 2 → Direction ι κ) (r : ℝ) :=
  2 * ∫ y in (-1 : ℝ)..1, ∑ j, density (f r y) (d r y j)

/-- Averaged linearized equations. Directions can be filled with zeros at
both poles since the integral does not depend on those two values. -/
def Regular (h : ℝ) (f : Profile ι κ) : Prop :=
  (∀ r, h < r → ContinuousOn (fun y => size (f r y)) (Icc (-1) 1)) ∧
  Tendsto (mass f) atTop (𝓝 0) ∧
  ∃ (F D : ℝ → ℝ) (d : ℝ → ℝ → Fin 2 → Direction ι κ),
    (∀ r, h < r → 0 < D r) ∧
    (∀ r, h < r → HasDerivAt (mass f) (F r / D r) r) ∧
    (∀ r, h < r → HasDerivAt F (total f d r) r) ∧
    Tendsto F (𝓝[>] h) (𝓝 0)

theorem vanishes {h : ℝ} {f : Profile ι κ} (hf : Regular h f) :
    ∀ r, h < r → ∀ y ∈ Icc (-1 : ℝ) 1, Zero (f r y) := by
  obtain ⟨hc, hm, F, D, d, hp, dm, dF, hF⟩ := hf
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hh (r : ℝ) (_ : h < r) : 0 ≤ total f d r :=
    mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hab.le
      (fun _ _ => Finset.sum_nonneg (fun _ _ => density_nonneg _ _)))
  intro r hr y hy
  apply size_zero
  by_contra! hpos
  exact (radial hp dm dF hh hF hm r hr).not_gt
    (intervalIntegral.integral_pos hab (hc r hr)
      (fun _ _ => by unfold size; positivity) ⟨y, hy, hpos⟩)

variable {Z A : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- Translate both the background Kerr profile and its nonzero spin. -/
def shift (D : Data Z A ι κ) (k z : Z) := eqs D (k + z) - eqs D k

omit [CompleteSpace Z] in
theorem shifted_analytic (D : Data Z A ι κ) (k : Z) : AnalyticAt ℝ (shift D k) 0 := by
  have h : AnalyticAt ℝ (fun z : Z => k + z) 0 := analyticAt_const.add analyticAt_id
  exact ((RotationCoupling.analytic D _).comp h).sub analyticAt_const

omit [CompleteSpace Z] in
theorem fixed_parameters (D : Data Z A ι κ) (k z : Z)
    (hz : fderiv ℝ (shift D k) 0 z = 0) : D.par z = 0 := by
  let π := ContinuousLinearMap.fst ℝ (Params ι) (Rows A ι κ)
  have he : π ∘ shift D k = D.par := by
    funext y
    change D.par (k + y) - D.par k = D.par y
    rw [map_add, add_sub_cancel_left]
  have hd := π.hasFDerivAt.comp 0 (shifted_analytic D k).hasStrictFDerivAt.hasFDerivAt
  rw [he] at hd
  have hh : D.par = π.comp (fderiv ℝ (shift D k) 0) := D.par.hasFDerivAt.unique hd
  exact (DFunLike.congr_fun hh z).trans (by rw [ContinuousLinearMap.comp_apply, hz, map_zero])

/-- Conditional finite-spin theorem. The comparison isomorphism T can have
a noncompact lower triangular entry. No hypothesis of zero kernel is needed.
The increment p includes variations of spin as well as all charges. -/
theorem branch (D : Data Z A ι κ) (k : Z) (h : ℝ) (fields : Z → Profile ι κ)
    (T : Z ≃L[ℝ] Output A ι κ)
    (hc : IsCompactOperator (T.toContinuousLinearMap - fderiv ℝ (shift D k) 0))
    (faithful : ∀ z, D.par z = 0 →
      (∀ r, h < r → ∀ y ∈ Icc (-1 : ℝ) 1, Zero (fields z r y)) → z = 0)
    (flux : ∀ z, fderiv ℝ (shift D k) 0 z = 0 → Regular h (fields z)) :
    (∃ G : Output A ι κ → Z, AnalyticAt ℝ G 0 ∧ G 0 = 0 ∧
      (∀ᶠ z in 𝓝 0, G (shift D k z) = z) ∧
      (∀ᶠ b in 𝓝 0, eqs D (k + G b) = b + eqs D k)) ∧
    ∀ p : Params ι, Converges (shift D k) (p, 0) := by
  have ha := shifted_analytic D k
  have hn : shift D k 0 = 0 := by simp [shift]
  have hz (z : Z) (hz : fderiv ℝ (shift D k) 0 z = 0) : z = 0 :=
    faithful z (fixed_parameters D k z hz) (vanishes (flux z hz))
  refine ⟨?_, fun p => converge _ ha hn T hc hz⟩
  obtain ⟨L, hL⟩ := linear_inverse _ T hc hz
  have hd : HasStrictFDerivAt (shift D k) L.toContinuousLinearMap 0 := by
    rw [hL]; exact ha.hasStrictFDerivAt
  let R := hd.toOpenPartialHomeomorph (shift D k)
  have hx : (0 : Z) ∈ R.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  obtain ⟨p, hp⟩ := ha
  have h1 : p 1 = (continuousMultilinearCurryFin1 ℝ Z _).symm L.toContinuousLinearMap :=
    (continuousMultilinearCurryFin1 ℝ Z _).eq_symm_apply.mpr
      (hp.hasFDerivAt.unique hd.hasFDerivAt)
  have hi : AnalyticAt ℝ R.symm (shift D k 0) :=
    (R.hasFPowerSeriesAt_symm hx hp (i := L) h1).analyticAt
  have hr : ∀ᶠ b in 𝓝 (shift D k 0), shift D k (R.symm b) = b := hd.eventually_right_inverse
  have he : R.symm (shift D k 0) = 0 := R.left_inv hx
  rw [hn] at hi he hr
  refine ⟨R.symm, hi, he, hd.eventually_left_inverse, ?_⟩
  filter_upwards [hr] with b hb
  exact sub_eq_iff_eq_add.mp hb

end RotationJacobi
