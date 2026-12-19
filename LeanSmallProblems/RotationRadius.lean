module
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! # The nearest square-root obstruction on a charged Kerr–Newman line
The real charge displacement is continued to a complex variable. The sign
of the unit direction is chosen so its initial projection c is nonnegative.
See notes/rotation-radius.md for the application to the exterior profiles. -/
@[expose] public section
noncomputable section
namespace RotationRadius
open Complex
open scoped NNReal

/-- u and v are the nonnegative coordinates of the branch point, before
translating by the initial projection c. -/
structure Roots (H J : ℝ) where
  u : ℝ
  v : ℝ
  hu : 0 ≤ u
  hv : 0 < v
  diff : v ^ 2 = u ^ 2 + H
  prod : u * v = |J|

variable {H J c : ℝ}

def Roots.distSq (p : Roots H J) (c : ℝ) := (p.u - c) ^ 2 + p.v ^ 2

theorem cut_distance (p : Roots H J) (hH : 0 < H) (hc : 0 ≤ c)
    {x y : ℝ} (h : x ^ 2 + H ≤ y ^ 2) (hp : x * y = -J) :
    p.distSq c ≤ (x - c) ^ 2 + y ^ 2 := by
  have hx := abs_nonneg x
  have hy := abs_nonneg y
  have hu := p.hu
  have hv := p.hv
  have he : |x| * |y| = p.u * p.v := by rw [← abs_mul, hp, abs_neg, p.prod]
  have hxy : |x| ≤ p.u := by
    by_contra! ha
    have hg : p.v < |y| := by nlinarith [sq_abs x, sq_abs y, p.diff]
    nlinarith [mul_lt_mul_of_pos_right ha hv, mul_le_mul_of_nonneg_left hg.le hx]
  have hyy : p.v ≤ |y| := by
    by_cases hz : p.u = 0
    · nlinarith [sq_abs y, p.diff, sq_nonneg x]
    by_contra! ha
    nlinarith [mul_le_mul_of_nonneg_right hxy hy,
      mul_lt_mul_of_pos_left ha (lt_of_le_of_ne hu (Ne.symm hz))]
  have h1 : 0 ≤ p.v - p.u := by nlinarith [p.diff]
  have h2 : (p.v - p.u) ^ 2 ≤ (|y| - |x|) ^ 2 :=
    pow_le_pow_left₀ h1 (by linarith) 2
  unfold Roots.distSq
  nlinarith [sq_abs x, sq_abs y, mul_le_mul_of_nonneg_right ((le_abs_self x).trans hxy) hc]

def rad (H J c : ℝ) (z : ℂ) := (z + (c : ℂ)) ^ 2 + H + (2 * J : ℂ) * I

theorem avoids_cut (p : Roots H J) (hH : 0 < H) (hc : 0 ≤ c)
    {z : ℂ} (hz : ‖z‖ ^ 2 < p.distSq c) : rad H J c z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra! bad
  simp [rad, pow_two] at bad
  have h := cut_distance p hH hc (x := z.re + c) (y := z.im) (by linarith) (by linarith)
  rw [← normSq_eq_norm_sq, normSq_apply] at hz
  linarith

theorem root_series (p : Roots H J) (hH : 0 < H) (hc : 0 ≤ c)
    {R : ℝ≥0} (hr : 0 < R) (hd : (R : ℝ) ^ 2 < p.distSq c) :
    let f := fun z => Complex.sqrt (rad H J c z)
    HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 R) 0 R := by
  intro f
  apply DifferentiableOn.hasFPowerSeriesOnBall _ hr
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have h := avoids_cut p hH hc ((pow_le_pow_left₀ (norm_nonneg _) hz 2).trans_lt hd)
  exact ((Complex.differentiableAt_sqrt h).comp z
    (show DifferentiableAt ℂ (rad H J c) z by unfold rad; fun_prop)).differentiableWithinAt

theorem obstruction (p : Roots H J) (hJ : 0 ≤ J) (c : ℝ) :
    ∃ z : ℂ, ‖z‖ ^ 2 = p.distSq c ∧ rad H J c z = 0 ∧
      ∀ f : ℂ → ℂ, DifferentiableAt ℂ f z →
      ¬ (fun w => f w ^ 2) =ᶠ[nhds z] rad H J c := by
  let z : ℂ := ⟨p.u - c, -p.v⟩
  have hp := p.prod
  rw [abs_of_nonneg hJ] at hp
  have he : rad H J c z = 0 := by
    apply Complex.ext <;> simp [rad, z, pow_two] <;> nlinarith [p.diff]
  refine ⟨z, ?_, he, ?_⟩
  · rw [← normSq_eq_norm_sq, normSq_apply]
    simp [Roots.distSq, z, pow_two]
  intro f hf h
  have hf0 : f z = 0 := by
    have h0 : f z ^ 2 = 0 := h.eq_of_nhds.trans he
    simpa using h0
  have h1 := (hf.hasDerivAt.pow 2).congr_of_eventuallyEq h.symm
  have h2 := ((((hasDerivAt_id' z).add_const (c : ℂ)).pow 2).add_const (H : ℂ)).add_const
    ((2 * J : ℂ) * I)
  have hh := congrArg Complex.im (h1.unique h2)
  simp [hf0, z] at hh
  linarith [p.hv]


theorem right_half {z : ℂ} (hz : z ∈ slitPlane) : 0 < z.sqrt.re := by
  have he : z.sqrt ^ 2 = z := by
    rw [Complex.sqrt, ← cpow_mul_nat]
    norm_num
  have h0 : 0 ≤ z.sqrt.re := by
    rw [Complex.sqrt_eq_real_add_ite]
    split <;> simpa using Real.sqrt_nonneg ((‖z‖ + z.re) / 2)
  refine lt_of_le_of_ne h0 ?_
  intro h
  rw [← he, mem_slitPlane_iff] at hz
  simp [pow_two, ← h] at hz
  nlinarith [sq_nonneg z.sqrt.im]

/-- For A = R + ia and B = R - ia, the two factors of Σ lie on
the segment from A to B. -/
theorem segment_ne {A B : ℂ} (ha : 0 < A.re) (hb : 0 < B.re) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) : (t : ℂ) * A + (1 - (t : ℂ)) * B ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  simp at hh
  rcases ht.eq_or_lt with e|e
  · subst t; simp at hh; linarith
  nlinarith [mul_pos e ha, mul_nonneg (sub_nonneg.mpr ht') hb.le]

/-- d = √(Δ S) and the two factors are K ± a d. -/
theorem metric_ne {A B a : ℂ} {d : ℝ} (ha : |d| < A.re) (hb : |d| < B.re)
    (he : A - B = 2 * I * a) : A * B - a * (d : ℂ) ≠ 0 := by
  have hA := ha.trans_le ((le_abs_self A.re).trans (abs_re_le_norm A))
  have hB := hb.trans_le ((le_abs_self B.re).trans (abs_re_le_norm B))
  have h : 2 * ‖a‖ ≤ ‖A‖ + ‖B‖ := by
    have ht := norm_sub_le A B
    rw [he, norm_mul, norm_mul, norm_I, mul_one] at ht
    simpa using ht
  intro hz
  have ht := congrArg norm (sub_eq_zero.mp hz)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs] at ht
  nlinarith [mul_lt_mul_of_pos_left hB ((abs_nonneg _).trans_lt hA),
    mul_lt_mul_of_pos_left hA ((abs_nonneg _).trans_lt hB),
    mul_le_mul_of_nonneg_right h (abs_nonneg d)]

/-- Rational enclosure at M=1, J=4 / 5, total charge 1 / 2. -/
theorem example_radius (p : Roots (11 / 100) (4 / 5)) :
    (99476 / 100000 : ℝ) ^ 2 < p.distSq (1 / 2) ∧
    p.distSq (1 / 2) < (99477 / 100000 : ℝ) ^ 2 := by
  have hp := p.prod
  norm_num at hp
  have he : (p.v ^ 2 + p.u ^ 2) ^ 2 = (11 / 100 : ℝ)^2 + 4 * (4 / 5 : ℝ)^2 := by
    have hm := congrArg (fun x : ℝ => x ^ 2) hp
    have hd := congrArg (fun x : ℝ => x ^ 2) (show p.v ^ 2 - p.u ^ 2 = 11 / 100 by
      linarith [p.diff])
    linarith
  have h1 : 1.6037767 < p.v ^ 2 + p.u ^ 2 := by
    by_contra! h
    nlinarith [sq_nonneg p.v, sq_nonneg p.u]
  have h2 : p.v ^ 2 + p.u ^ 2 < 1.6037768 := by
    by_contra! h
    nlinarith
  have h3 : 0.864227 < p.u := by nlinarith [p.diff, p.hu]
  have h4 : p.u < 0.864228 := by nlinarith [p.diff, p.hu]
  unfold Roots.distSq
  constructor <;> linarith

end RotationRadius
