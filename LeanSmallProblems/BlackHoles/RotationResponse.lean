module
public import LeanSmallProblems.BlackHoles.RotationSplit
public import LeanSmallProblems.BlackHoles.RotationBarrier
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Pointwise linear response to a charge imbalance
Subtracting a multiple of the state from its derivative preserves the
skew terms in both Jacobi systems. A radial comparison function bounds
the regularized length down to the horizon. -/
@[expose] public section
noncomputable section
namespace RotationResponse
open RotationSplit RotationBarrier Set

theorem aligned_shift (a : Base) (z d : Aligned) (t : ℝ) :
    0 ≤ aligned a z d -
      2 * t * (z.v * d.v + z.w * d.w + z.e * d.e + z.b * d.b) +
      t ^ 2 * (z.v ^ 2 + z.w ^ 2 + z.e ^ 2 + z.b ^ 2) := by
  refine (aligned_nonneg a z
    ⟨d.v - t * z.v, d.w - t * z.w, d.e - t * z.e, d.b - t * z.b⟩).trans_eq ?_
  unfold aligned
  dsimp only
  ring

theorem pair_shift {s : ℝ} (hs : s ^ 2 ≤ 1) (a : Base) (z d : Pair) (t : ℝ) :
    0 ≤ transverse s a z d - 2 * t * (z.e * d.e + z.b * d.b + z.u * d.u) +
      t ^ 2 * (z.e ^ 2 + z.b ^ 2 + z.u ^ 2) := by
  refine (transverse_nonneg hs a z ⟨d.e - t * z.e, d.b - t * z.b,
    d.u - t * z.u⟩).trans_eq ?_
  unfold transverse
  dsimp only
  ring

/-- E is a directional Jacobi energy, m the squared length, d half its derivative. -/
theorem kato {E m d ε : ℝ} (hm : 0 ≤ m) (he : 0 < ε)
    (hq : ∀ t : ℝ, 0 ≤ E - 2 * t * d + t ^ 2 * m) :
    d ^ 2 / (m + ε ^ 2) ≤ E := by
  have h : 0 < m + ε ^ 2 := by positivity
  have ht := hq (d / (m + ε ^ 2))
  have ha := add_nonneg ht (sq_nonneg (d / (m + ε ^ 2) * ε))
  field_simp at ha ⊢
  nlinarith [show 0 < m + ε ^ 2 by positivity]

/-- Absolute bound for the rotating electromagnetic source numerator. -/
theorem source (R a y : ℝ) :
    |R ^ 4 - 6 * a ^ 2 * R ^ 2 * y ^ 2 + a ^ 4 * y ^ 4| ≤ (R ^ 2 + a ^ 2 * y ^ 2) ^ 2 := by
  rw [abs_le]
  constructor
  · linarith [sq_nonneg (R ^ 2 - a ^ 2 * y ^ 2)]
  · linarith [sq_nonneg (a * R * y)]

/-- x = h/r, k = M - h / 2, and P = h + k. -/
def barrier (h k C x : ℝ) := (2 * C / ((h + k) * k)) * Real.log ((h + k * x) / h)
def slope (h k C x : ℝ) := 2 * C / ((h + k) * (h + k * x))

variable {h k : ℝ}

theorem barrier_deriv (hh : 0 < h) (hk : 0 < k) (C : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (barrier h k C) (slope h k C x) x := by
  have hd : 0 < h + k * x := by positivity
  have ha := (((hasDerivAt_id' x).const_mul k).const_add h).div_const h
  convert (ha.log (div_pos hd hh).ne').const_mul (2 * C / ((h + k) * k)) using 1
  · rfl
  unfold slope
  field_simp

theorem barrier_flux (hh : 0 < h) (hk : 0 < k) (C : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun t => (1 - t) * slope h k C t) (-(2 * C) / (h + k * x) ^ 2) x := by
  have hd : 0 < h + k * x := by positivity
  have ha := (((hasDerivAt_id' x).const_mul k).const_add h).const_mul (h+k)
  convert ((hasDerivAt_id' x).const_sub 1).mul
    ((hasDerivAt_const x (2 * C)).div ha (mul_pos (by positivity) hd).ne') using 1
  · rfl
  simp only [Pi.div_apply]
  field_simp
  ring

/-- The scalar input is the regularized norm minus ε. -/
theorem estimate (hh : 0 < h) (hk : 0 < k) (C : ℝ) (u : Field)
    (hs : ∀ z ∈ box, 0 < z.1 → -(2 * C) * z.1 ^ 2 / (h + k * z.1) ^ 2 ≤ u.lap z)
    (z : Point) (hz : z ∈ box) : u.f z ≤ barrier h k C z.1 := by
  let v : Field :=
    { f := fun w => u.f w - barrier h k C w.1
      dx := fun w => u.dx w - slope h k C w.1
      dy := u.dy
      A := fun w => u.A w - (-(2 * C) / (h + k * w.1) ^ 2)
      B := u.B
      cont := u.cont.sub (fun w hw =>
        ((barrier_deriv hh hk C hw.1.1).continuousAt.comp
          continuous_fst.continuousAt).continuousWithinAt)
      infinity := by
        intro y hy
        simp [u.infinity y hy, barrier, div_self hh.ne']
      dr := fun x hx y hy => (u.dr x hx y hy).fun_sub (barrier_deriv hh hk C hx.1.le)
      da := fun x hx y hy => (u.da x hx y hy).sub_const (barrier h k C x)
      fr := by
        intro x hx y hy
        convert (u.fr x hx y hy).fun_sub (barrier_flux hh hk C hx.1.le) using 1
        funext t
        exact mul_sub _ _ _
      fa := u.fa }
  have hv (w : Point) (hw : w ∈ box) (hx : 0 < w.1) :
      -(0 * w.1 ^ 2) ≤ 1 * v.lap w := by
    have h1 := hs w hw hx
    simp only [v, Field.lap] at h1 ⊢
    rw [mul_comm (-(2 * C)), mul_div_assoc] at h1
    linarith
  have hf := comparison v 1 0 hv z hz
  simpa [v, sub_nonpos] using hf


/-- Let ε decrease to zero, without differentiating a norm at a zero. -/
theorem limit_estimate (hh : 0 < h) (hk : 0 < k) (C : ℝ)
    (z : Point) (hz : z ∈ box) (m : ℝ)
    (he : ∀ ε : ℝ, 0 < ε → ∃ u : Field, u.f z = Real.sqrt (m + ε ^ 2) - ε ∧
      ∀ w ∈ box, 0 < w.1 → -(2 * C) * w.1 ^ 2 / (h + k * w.1) ^ 2 ≤ u.lap w) :
    Real.sqrt m ≤ barrier h k C z.1 := by
  by_contra! ht
  let ε := (Real.sqrt m - barrier h k C z.1) / 2
  obtain ⟨u, hu, hs⟩ := he ε (by unfold ε; linarith)
  have h1 := estimate hh hk C u hs z hz
  rw [hu] at h1
  have h2 := Real.sqrt_le_sqrt (show m ≤ m + ε ^ 2 by linarith [sq_nonneg ε])
  unfold ε at h1 h2
  linarith

/-- Varying Q₁ alone gives C = 1 / √2 at the two-charge example. -/
theorem example_bound (hh : 0 < h) (he : h ^ 2 = 11 / 25) (hk : k = 1 - h / 2)
    {C x : ℝ} (hc : 0 ≤ C) (hc2 : C ^ 2 = 1 / 2) (hx : x ∈ Icc (0 : ℝ) 1) :
    barrier h k C x < 1.11 := by
  have h1 : 0.6633 < h := by nlinarith
  have h2 : h < 1 := by nlinarith
  have hk' : 0 < k := by linarith
  have hp : (h + k) * k = 0.89 := by rw [hk]; nlinarith
  have hc' : C < 0.70711 := by nlinarith
  have hx0 := hx.1
  have h3 : 0 < (h + k * x) / h := by positivity
  have h4 : (h + k * x) / h ≤ 2.008 := by
    rw [div_le_iff₀ hh]
    linarith [mul_le_mul_of_nonneg_left hx.2 hk'.le]
  have h5 := Real.log_le_sub_one_of_pos (half_pos h3)
  rw [Real.log_div h3.ne' (by norm_num : (2 : ℝ) ≠ 0)] at h5
  have h6 : Real.log ((h + k * x) / h) ≤ 0.69715 := by linarith [Real.log_two_lt_d9]
  unfold barrier
  rw [hp]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h6 (by positivity)) ?_
  norm_num at hc' ⊢
  linarith only [hc']

end RotationResponse
