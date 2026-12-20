module
public import LeanSmallProblems.BlackHoles.RotationKerr

/-! # Exact spin dependence of the leading scalar response

R is the Boyer–Lindquist radius. B is one component of the vector sum of
squared electric charges times the coupling vectors. The coefficient is
second order in charge, with no truncation in the Kerr spin parameter a.
-/
@[expose] public section
noncomputable section
namespace RotationScalar
open Filter Topology

def sigma (a r y : ℝ) := r ^ 2 + a ^ 2 * y ^ 2
def delta (M a r : ℝ) := r ^ 2 - 2 * M * r + a ^ 2
def polynomial (a r y : ℝ) := r ^ 4 - 6 * a ^ 2 * r ^ 2 * y ^ 2 + a ^ 4 * y ^ 4
def profile (M a B r y : ℝ) := -(B / M) * (r / sigma a r y)

variable {M a B r y : ℝ}

theorem sigma_pos (a y : ℝ) (hr : 0 < r) : 0 < sigma a r y := by
  unfold sigma; positivity

/-- The electric-minus-magnetic source, using the numerators in RotationKerr. -/
theorem maxwell_source (M a r y : ℝ) :
    let K := r ^ 2 + a ^ 2
    let D := K ^ 2 - a ^ 2 * delta M a r * (1 - y ^ 2)
    let U := r ^ 2 - a ^ 2 * y ^ 2
    (K * U) ^ 2 - (-2 * a * r * y * K) ^ 2 +
      (1 - y ^ 2) * delta M a r * ((-2 * a ^ 2 * r * y) ^ 2 - (-a * U) ^ 2) =
      D * polynomial a r y := by
  unfold polynomial
  dsimp
  ring

def radial (M a B r y : ℝ) := B / M * (r ^ 2 - a ^ 2 * y ^ 2) / sigma a r y ^ 2
def polar (M a B r y : ℝ) := B / M * (2 * a ^ 2 * r * y) / sigma a r y ^ 2

theorem radial_deriv (M a B y : ℝ) (hr : 0 < r) :
    HasDerivAt (fun t => profile M a B t y) (radial M a B r y) r := by
  have hd : HasDerivAt (fun t => sigma a t y) (2 * r) r := by
    simpa [sigma] using ((hasDerivAt_id' r).pow 2).add_const (a ^ 2 * y ^ 2)
  have hf := ((hasDerivAt_id' r).div hd (sigma_pos a y hr).ne').const_mul (-(B / M))
  convert hf using 1 <;> try rfl
  unfold radial sigma
  ring

theorem polar_deriv (M a B y : ℝ) (hr : 0 < r) :
    HasDerivAt (profile M a B r) (polar M a B r y) y := by
  have hd : HasDerivAt (fun y => sigma a r y) (a ^ 2 * (2 * y)) y := by
    simpa [sigma] using (((hasDerivAt_id' y).pow 2).const_mul (a ^ 2)).const_add (r ^ 2)
  have hf := ((hasDerivAt_const y r).div hd (sigma_pos a y hr).ne').const_mul (-(B / M))
  convert hf using 1 <;> try rfl
  unfold polar sigma
  ring

/-- The actual second-order operator, with no formal derivative placeholders. -/
def lap (M a : ℝ) (f : ℝ → ℝ → ℝ) (r y : ℝ) :=
  deriv (fun t => delta M a t * deriv (fun u => f u y) t) r +
    deriv (fun s => (1 - s ^ 2) * deriv (f r) s) y

theorem equation (a B y : ℝ) (hM : 0 < M) (hr : 0 < r) :
    lap M a (profile M a B) r y =
      2 * B * polynomial a r y / sigma a r y ^ 3 := by
  have hs := sigma_pos a y hr
  have hd : HasDerivAt (fun r => delta M a r) (2 * r - 2 * M) r := by
    simpa [delta] using (((hasDerivAt_id' r).pow 2).sub
      ((hasDerivAt_id' r).const_mul (2 * M))).add_const (a ^ 2)
  have hsr : HasDerivAt (fun t => sigma a t y) (2 * r) r :=
    by simpa [sigma] using ((hasDerivAt_id' r).pow 2).add_const (a ^ 2 * y ^ 2)
  have hsy : HasDerivAt (fun y => sigma a r y) (a ^ 2 * (2 * y)) y :=
    by simpa [sigma] using (((hasDerivAt_id' y).pow 2).const_mul (a ^ 2)).const_add (r ^ 2)
  have dr := hd.mul (((((hasDerivAt_id' r).pow 2).sub_const (a ^ 2 * y ^ 2)).const_mul
    (B / M)).div (hsr.pow 2) (pow_ne_zero 2 hs.ne'))
  have dy := (((hasDerivAt_id' y).pow 2).const_sub 1).mul
    ((((hasDerivAt_id' y).const_mul (2 * a ^ 2 * r)).const_mul (B / M)).div
      (hsy.pow 2) (pow_ne_zero 2 hs.ne'))
  have er : (fun t => delta M a t * deriv (fun u => profile M a B u y) t) =ᶠ[𝓝 r]
      (fun t => delta M a t * radial M a B t y) := by
    filter_upwards [lt_mem_nhds hr] with t ht using by rw [(radial_deriv M a B y ht).deriv]
  have ey : (fun s => (1 - s ^ 2) * deriv (profile M a B r) s) =ᶠ[𝓝 y]
      (fun s => (1 - s ^ 2) * polar M a B r s) :=
    Eventually.of_forall fun s => by dsimp only; rw [(polar_deriv M a B s hr).deriv]
  unfold lap
  rw [er.deriv_eq, ey.deriv_eq]
  have rr := dr.deriv
  have yy := dy.deriv
  change deriv (fun t => delta M a t * radial M a B t y) r = _ at rr
  change deriv (fun s => (1 - s ^ 2) * polar M a B r s) y = _ at yy
  rw [rr, yy]
  simp only [Pi.pow_apply, Pi.div_apply]
  field_simp
  unfold sigma delta polynomial
  ring


theorem static (aB : ℝ) (hr : 0 < r) (hM : 0 < M) (y : ℝ) :
    profile M 0 aB r y = RotationBalance.response (2 * M) aB r := by
  simp only [profile, sigma, RotationBalance.response, zero_pow (by decide : 2 ≠ 0), zero_mul,
    add_zero]
  field_simp

theorem strict_sign (a y : ℝ) (hM : 0 < M) (hr : 0 < r) (hb : B ≠ 0) :
    B * profile M a B r y < 0 := by
  have hp := sigma_pos a y hr
  rw [show B * profile M a B r y = -(B ^ 2 * r / (M * sigma a r y)) by
    unfold profile; ring]
  exact neg_neg_of_pos (by positivity)

theorem detects {ι κ : Type*} [Fintype ι] (α : ι → κ → ℝ) (Q : ι → ℝ)
    (a y : ℝ) (hM : 0 < M) (hr : 0 < r) :
    (∀ k, profile M a (RotationBalance.source α Q k) r y = 0) ↔
      RotationBalance.Balanced α Q := by
  constructor
  · intro h k
    by_contra hn
    have hs := strict_sign a y hM hr hn
    rw [h k, mul_zero] at hs
    exact lt_irrefl _ hs
  · intro h k
    simp [profile, h k]

/-- Amplitude at either pole relative to the equator on the outer Kerr horizon. -/
theorem pole_factor (B : ℝ) (hM : 0 < M) (hr : M < r) (hd : delta M a r = 0)
    (hy : y ^ 2 = 1) :
    profile M a B r y = r / (2 * M) * profile M a B r 0 ∧
    1 / 2 < r / (2 * M) ∧ r / (2 * M) ≤ 1 := by
  have h0 := hM.trans hr
  unfold delta at hd
  have he : sigma a r y = 2 * M * r := by unfold sigma; rw [hy, mul_one]; linarith
  refine ⟨?_, (lt_div_iff₀ (by positivity)).mpr (by linarith),
    (div_le_iff₀ (by positivity)).mpr ?_⟩
  · unfold profile
    rw [he, show sigma a r 0 = r ^ 2 by simp [sigma]]
    field_simp
  · apply le_of_mul_le_mul_right _ h0
    nlinarith [sq_nonneg a]

theorem pole_polynomial (hd : delta M a r = 0) :
    polynomial a r 1 = 4 * r ^ 2 * (M ^ 2 - 2 * a ^ 2) := by
  unfold polynomial
  unfold delta at hd
  linear_combination (r ^ 2 + a ^ 2 + 2 * M * r) * hd

/-- The sign transition of the source anywhere in the exterior can be
tested at the horizon pole alone. The scalar itself retains its sign. -/
theorem source_threshold (hM : 0 < M) (hr : M < r) (hd : delta M a r = 0) :
    (∃ R y : ℝ, r ≤ R ∧ y ^ 2 ≤ 1 ∧ polynomial a R y < 0) ↔ M ^ 2 < 2 * a ^ 2 := by
  have h0 := hM.trans hr
  have ha : a ^ 2 < r ^ 2 := by
    unfold delta at hd
    nlinarith [mul_pos (sub_pos.mpr hr) h0]
  constructor
  · rintro ⟨R, y, hR, hy, hn⟩
    have hu : 0 ≤ R ^ 2 - r ^ 2 * y ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg r)]
    have hv : 0 ≤ 6 * r ^ 2 * R ^ 2 - a ^ 2 * (R ^ 2 + r ^ 2 * y ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_right ha.le (sq_nonneg R),
        mul_le_mul_of_nonneg_left hu (sq_nonneg a), mul_nonneg (sq_nonneg r) (sq_nonneg R)]
    have hx : 0 ≤ r ^ 4 * polynomial a R y - R ^ 4 * polynomial a r 1 := by
      rw [show r ^ 4 * polynomial a R y - R ^ 4 * polynomial a r 1 =
        a ^ 2 * (R ^ 2 - r ^ 2 * y ^ 2) *
          (6 * r ^ 2 * R ^ 2 - a ^ 2 * (R ^ 2 + r ^ 2 * y ^ 2)) by unfold polynomial; ring]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) hu) hv
    rw [pole_polynomial hd] at hx
    by_contra! h
    have hh := mul_nonneg (show 0 ≤ R ^ 4 by positivity)
      (mul_nonneg (show 0 ≤ 4 * r ^ 2 by positivity) (sub_nonneg.mpr h))
    linarith [mul_neg_of_pos_of_neg (show 0 < r ^ 4 by positivity) hn]
  · intro h
    refine ⟨r, 1, le_rfl, by norm_num, ?_⟩
    rw [pole_polynomial hd]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr h)

end RotationScalar
