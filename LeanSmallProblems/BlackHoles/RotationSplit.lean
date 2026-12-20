module
public import LeanSmallProblems.BlackHoles.RotationJacobi
public import LeanSmallProblems.BlackHoles.RotationBalance

/-! # The aligned and transverse linearized systems at a balanced charged solution

The two identities compute one directional contribution to half the
Laplacian of the squared length of a Jacobi field. Directions are weighted
by the square roots of the radial and angular divergence coefficients.
See notes/rotation-bridge.md for the projection and boundary conditions.
-/
@[expose] public section
noncomputable section
namespace RotationSplit

/-- Background gradients p = du, q = exp(-u) twist, and the two
electromagnetic gradients scaled by exp(-u/2). -/
structure Base where
  p : ℝ
  q : ℝ
  X : ℝ
  Y : ℝ

structure Aligned where
  v : ℝ
  w : ℝ
  e : ℝ
  b : ℝ

structure Pair where
  e : ℝ
  b : ℝ
  u : ℝ

def aligned (a : Base) (z d : Aligned) :=
  let p := a.p
  let q := a.q
  let X := a.X
  let Y := a.Y
  let T := X ^ 2 + Y ^ 2
  let D := p ^ 2 / 4 + q ^ 2 / 2 + T
  let dq := d.w + p * z.w - q * z.v + 2 * (z.e * Y - z.b * X)
  let dX := d.e / 2 + p * z.e / 4 - z.v * X / 2
  let dY := d.b / 2 + p * z.b / 4 - z.v * Y / 2
  let Lv := -4 * (X * dX + Y * dY) - 2 * q * dq
  let Lw := (p ^ 2 + q ^ 2 + 2 * T) * z.w + 2 * q * d.v +
    (p * Y + 2 * q * X) * z.e + (-p * X + 2 * q * Y) * z.b - 2 * Y * d.e + 2 * X * d.b
  let Le := D * z.e + q * (d.b + p * z.b / 2) + 2 * X * d.v + 2 * Y * dq
  let Lb := D * z.b - q * (d.e + p * z.e / 2) + 2 * Y * d.v - 2 * X * dq
  d.v ^ 2 + d.w ^ 2 + d.e ^ 2 + d.b ^ 2 + z.v * Lv + z.w * Lw + z.e * Le + z.b * Lb

def frame (a : Base) (z d : Aligned) :=
  (d.v + a.q * z.w + a.X * z.e + a.Y * z.b) ^ 2 +
  (d.w - a.q * z.v + a.Y * z.e - a.X * z.b) ^ 2 +
  (d.e - a.X * z.v - a.Y * z.w - a.q * z.b / 2) ^ 2 +
  (d.b - a.Y * z.v + a.X * z.w + a.q * z.e / 2) ^ 2

def curvature (a : Base) (z : Aligned) :=
  (a.p * z.w - a.q * z.v) ^ 2 +
  (a.p * z.e - 2 * a.X * z.v) ^ 2 + (a.p * z.b - 2 * a.Y * z.v) ^ 2 +
  (a.q * z.e - 2 * a.X * z.w) ^ 2 + (a.q * z.b - 2 * a.Y * z.w) ^ 2 +
  (2 * a.X * z.b - 2 * a.Y * z.e) ^ 2 +
  3 * (a.p * z.w - a.q * z.v + 2 * a.Y * z.e - 2 * a.X * z.b) ^ 2

theorem aligned_squares (a : Base) (z d : Aligned) :
    aligned a z d = frame a z d + curvature a z / 4 := by
  unfold aligned frame curvature
  dsimp only
  ring

theorem aligned_nonneg (a : Base) (z d : Aligned) : 0 ≤ aligned a z d := by
  rw [aligned_squares]
  unfold frame curvature
  positivity

/-- One singular mode of the charge-weighted coupling operator.
Putting the missing components equal to zero covers either type of nullspace. -/
def transverse (s : ℝ) (a : Base) (z d : Pair) :=
  let p := a.p
  let q := a.q
  let X := a.X
  let Y := a.Y
  let T := X ^ 2 + Y ^ 2
  let D := p ^ 2 / 4 + q ^ 2 / 2 + T
  let Le := D * z.e + q * (d.b + p * z.b / 2) - 2 * s * (X * d.u + q * Y * z.u)
  let Lb := D * z.b - q * (d.e + p * z.e / 2) + 2 * s * (Y * d.u - q * X * z.u)
  let Lu := 2 * s * (s * T * z.u + X * (d.e + p * z.e / 2) - Y * (d.b + p * z.b / 2))
  d.e ^ 2 + d.b ^ 2 + d.u ^ 2 + z.e * Le + z.b * Lb + z.u * Lu

def squares (s : ℝ) (a : Base) (z d : Pair) :=
  (d.u - s * (a.X * z.e - a.Y * z.b)) ^ 2 +
  (d.e - a.q * z.b / 2 + s * z.u * a.X) ^ 2 +
  (d.b + a.q * z.e / 2 - s * z.u * a.Y) ^ 2 +
  (a.p * z.e / 2 - a.q * z.b / 2 + s * z.u * a.X) ^ 2 +
  (a.p * z.b / 2 + a.q * z.e / 2 - s * z.u * a.Y) ^ 2 +
  (a.Y * z.e + a.X * z.b) ^ 2

theorem transverse_squares (s : ℝ) (a : Base) (z d : Pair) :
    transverse s a z d = squares s a z d +
      (1 - s ^ 2) * (a.X * z.e - a.Y * z.b) ^ 2 := by
  unfold transverse squares
  dsimp only
  ring

theorem transverse_nonneg {s : ℝ} (hs : s ^ 2 ≤ 1) (a : Base) (z d : Pair) :
    0 ≤ transverse s a z d := by
  rw [transverse_squares]
  exact add_nonneg (by unfold squares; positivity)
    (mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg _))

/-- Sharp for arbitrary numerical jets. No assertion of a physical zero
mode, instability or nonexistence follows from failure of this test. -/
theorem universal_iff (s : ℝ) :
    (∀ a z d, 0 ≤ transverse s a z d) ↔ s ^ 2 ≤ 1 := by
  constructor
  · intro h
    have hn := h ⟨0, 0, 1, 0⟩ ⟨1, 0, 0⟩ ⟨0, 0, s⟩
    rw [transverse_squares] at hn
    simpa [squares] using hn
  · exact fun hs => transverse_nonneg hs


section Mass
open Set Filter Topology MeasureTheory

variable {ι : Type*} [Fintype ι]

structure State (ι : Type*) where
  core : Aligned
  modes : ι → Pair

abbrev Profile (ι : Type*) := ℝ → ℝ → State ι
abbrev Gradient (ι : Type*) := ℝ → ℝ → Fin 2 → Base × State ι

def size (z : State ι) := z.core.v ^ 2 + z.core.w ^ 2 + z.core.e ^ 2 + z.core.b ^ 2 +
  ∑ i, ((z.modes i).e ^ 2 + (z.modes i).b ^ 2 + (z.modes i).u ^ 2)

def Vanishes (z : State ι) : Prop :=
  z.core.v = 0 ∧ z.core.w = 0 ∧ z.core.e = 0 ∧ z.core.b = 0 ∧
    ∀ i, (z.modes i).e = 0 ∧ (z.modes i).b = 0 ∧ (z.modes i).u = 0

theorem size_zero (z : State ι) (h : size z ≤ 0) : Vanishes z := by
  let f (i : ι) := (z.modes i).e ^ 2 + (z.modes i).b ^ 2 + (z.modes i).u ^ 2
  have hf (i : ι) : 0 ≤ f i := by unfold f; positivity
  have ht := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hf i)
  change z.core.v ^ 2 + z.core.w ^ 2 + z.core.e ^ 2 + z.core.b ^ 2 + (∑ i, f i) ≤ 0 at h
  have hc : 0 ≤ z.core.v ^ 2 + z.core.w ^ 2 + z.core.e ^ 2 + z.core.b ^ 2 := by positivity
  have he : z.core.v ^ 2 + z.core.w ^ 2 + z.core.e ^ 2 + z.core.b ^ 2 = 0 := by linarith
  have hv := sq_nonneg z.core.v
  have hw := sq_nonneg z.core.w
  have ha := sq_nonneg z.core.e
  have hb := sq_nonneg z.core.b
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
  intro i
  have hi : f i ≤ 0 := (Finset.single_le_sum (f := f) (fun j _ => hf j)
    (Finset.mem_univ i)).trans (by linarith)
  unfold f at hi
  exact ⟨by nlinarith [sq_nonneg (z.modes i).b, sq_nonneg (z.modes i).u],
    by nlinarith [sq_nonneg (z.modes i).e, sq_nonneg (z.modes i).u],
    by nlinarith [sq_nonneg (z.modes i).e, sq_nonneg (z.modes i).b]⟩

def density (s : ι → ℝ) (z : State ι) (g : Base × State ι) :=
  aligned g.1 z.core g.2.core + ∑ i, transverse (s i) g.1 (z.modes i) (g.2.modes i)

theorem density_nonneg {s : ι → ℝ} (hs : ∀ i, s i ^ 2 ≤ 1) (z : State ι) (g : Base × State ι) :
    0 ≤ density s z g :=
  add_nonneg (aligned_nonneg _ _ _) (Finset.sum_nonneg fun i _ => transverse_nonneg (hs i) _ _ _)

def mass (f : Profile ι) (r : ℝ) := ∫ y in (-1 : ℝ)..1, size (f r y)

def total (s : ι → ℝ) (f : Profile ι) (g : Gradient ι) (r : ℝ) :=
  2 * ∫ y in (-1 : ℝ)..1, ∑ j, density s (f r y) (g r y j)

/-- The endpoint and integrated Jacobi identities supplied by the PDE realization. -/
def Flux (h : ℝ) (s : ι → ℝ) (f : Profile ι) : Prop :=
  (∀ r, h < r → ContinuousOn (fun y => size (f r y)) (Icc (-1) 1)) ∧
  Tendsto (mass f) atTop (𝓝 0) ∧
  ∃ (F : ℝ → ℝ) (g : Gradient ι),
    (∀ r, h < r → HasDerivAt (mass f) (F r / (r * (r - h))) r) ∧
    (∀ r, h < r → HasDerivAt F (total s f g r) r) ∧
    Tendsto F (𝓝[>] h) (𝓝 0)

theorem zero_kernel {h : ℝ} (hh : 0 < h) {s : ι → ℝ} (hs : ∀ i, s i ^ 2 ≤ 1)
    {f : Profile ι} (hf : Flux h s f) :
    ∀ r, h < r → ∀ y ∈ Icc (-1 : ℝ) 1, Vanishes (f r y) := by
  obtain ⟨hc, hm, F, g, dm, dF, hF⟩ := hf
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hn (r : ℝ) (_ : h < r) : 0 ≤ total s f g r :=
    mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hab.le
      (fun _ _ => Finset.sum_nonneg (fun _ _ => density_nonneg hs _ _)))
  have hp (r : ℝ) (hr : h < r) : 0 < r * (r - h) := mul_pos (hh.trans hr) (sub_pos.mpr hr)
  intro r hr y hy
  apply size_zero
  by_contra! hpos
  exact (RotationJacobi.radial (D := fun r => r * (r - h)) hp dm dF hn hF hm r hr).not_gt
    (intervalIntegral.integral_pos hab (hc r hr)
      (fun _ _ => by unfold size; positivity) ⟨y, hy, hpos⟩)

end Mass

section Couplings
open RotationBalance
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p n : ι → ℝ}

/-- For the weighted family the charge-weighted coupling map is isometric
on the scalar hyperplane, also for mixed signs of the charges. -/
theorem weighted_isometry (hp : ∀ i, 0 < p i) (hn : ∀ i, n i ^ 2 = p i)
    (v : ι → ℝ) (hv : ∑ i, p i * v i = 0) :
    (∑ i, (n i * dot p (vec p i) v) ^ 2) = dot p v v := by
  unfold dot
  refine Finset.sum_congr rfl fun i _ => ?_
  change (n i * dot p (vec p i) v) ^ 2 = _
  rw [eval hp, hv, sub_zero, mul_pow, hn]
  ring

theorem weighted_balance (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hn : ∀ i, n i ^ 2 = p i) (t : ℝ) :
    Balanced (vec p) (fun i => t * n i) := by
  intro k
  unfold source
  have h : (∑ i, vec p i k * (t * n i) ^ 2) = t ^ 2 * ∑ i, p i * vec p k i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, hn]
    by_cases h : i = k
    · subst i; ring
    · simp [vec, h, Ne.symm h]
  rw [h, centered hp hs, mul_zero]

end Couplings

end RotationSplit
