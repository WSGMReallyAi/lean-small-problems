module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import LeanSmallProblems.BlackHoles.RotationFloorShells

/-! # A fixed involution and variable mixed charges
The normalized potential is f s t, with -1 ≤ s ≤ 1. The oriented drop
from a to b is positive precisely when the potential decreases.
-/
@[expose] public section
noncomputable section
namespace RotationFloorMix
open Real

def f (s t : ℝ) : ℝ := cosh t + s * sinh t

def slope (s t : ℝ) : ℝ := sinh t + s * cosh t

def normalized (s t : ℝ) : ℝ := slope s t / f s t

def drop (s a b : ℝ) : ℝ := 1 - f s b / f s a

theorem positive {s : ℝ} (hs : |s| ≤ 1) (t : ℝ) : 0 < f s t := by
  have h : |sinh t| < cosh t := by
    nlinarith [sq_abs (sinh t), cosh_sq_sub_sinh_sq t, cosh_pos t, abs_nonneg (sinh t)]
  have k : |s * sinh t| ≤ |sinh t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hs
  unfold f
  linarith [neg_le_abs (s * sinh t)]

theorem derivative (s t : ℝ) : HasDerivAt (f s) (slope s t) t :=
  (hasDerivAt_cosh t).add ((hasDerivAt_sinh t).const_mul s)

theorem factor (s t : ℝ) : slope s t = cosh t * (s + tanh t) := by
  rw [slope, tanh_eq_sinh_div_cosh, mul_add, mul_div_cancel₀ _ (cosh_pos t).ne']
  ring

theorem stationary (s t : ℝ) : deriv (f s) t = 0 ↔ s = -tanh t := by
  rw [(derivative s t).deriv, factor, mul_eq_zero]
  simp [(cosh_pos t).ne', eq_neg_iff_add_eq_zero]

theorem increasingAt (s t : ℝ) : 0 < deriv (f s) t ↔ -tanh t < s := by
  rw [(derivative s t).deriv, factor, mul_pos_iff_of_pos_left (cosh_pos t)]
  constructor <;> intro h <;> linarith

theorem decreasingAt (s t : ℝ) : deriv (f s) t < 0 ↔ s < -tanh t := by
  rw [(derivative s t).deriv, factor]
  constructor
  · intro h
    by_contra! le
    exact h.not_ge (mul_nonneg (cosh_pos _).le (by linarith))
  · exact fun h => mul_neg_of_pos_of_neg (cosh_pos _) (by linarith)

theorem rawDifference (s u t : ℝ) : f u t - f s t = (u - s) * sinh t := by
  unfold f
  ring

theorem normalizedDifference {s u : ℝ} (hs : |s| ≤ 1) (hu : |u| ≤ 1) (t : ℝ) :
    normalized u t - normalized s t = (u - s) / (f u t * f s t) := by
  have h : slope u t * f s t - f u t * slope s t = u - s := by
    unfold slope f
    linear_combination (u - s) * cosh_sq_sub_sinh_sq t
  unfold normalized
  rw [div_sub_div _ _ (positive hu t).ne' (positive hs t).ne', h]

theorem normalizedStrict {s u : ℝ} (hs : |s| ≤ 1) (hu : |u| ≤ 1)
    (lt : s < u) (t : ℝ) : normalized s t < normalized u t := by
  rw [← sub_pos, normalizedDifference hs hu]
  exact div_pos (sub_pos.mpr lt) (mul_pos (positive hu t) (positive hs t))

theorem recenter {s : ℝ} (hs : |s| ≤ 1) (a b : ℝ) :
    f s b / f s a = f (normalized s a) (b - a) := by
  have h : f s b = cosh (b - a) * f s a + slope s a * sinh (b - a) := by
    have co := cosh_add (b - a) a
    have si := sinh_add (b - a) a
    rw [sub_add_cancel] at co si
    unfold f slope
    rw [co, si]
    ring
  rw [div_eq_iff (positive hs a).ne', h]
  change _ = (cosh (b - a) + slope s a / f s a * sinh (b - a)) * f s a
  have pos := positive hs a
  field_simp

theorem determinant (s u a b : ℝ) :
    f s b * f u a - f u b * f s a = (u - s) * sinh (a - b) := by
  unfold f
  rw [sinh_sub]
  ring

theorem dropDifference {s u : ℝ} (hs : |s| ≤ 1) (hu : |u| ≤ 1) (a b : ℝ) :
    drop u a b - drop s a b = (u - s) * sinh (a - b) / (f s a * f u a) := by
  unfold drop
  rw [sub_sub_sub_cancel_left, div_sub_div _ _ (positive hs a).ne' (positive hu a).ne',
    mul_comm (f s a) (f u b), determinant]

theorem dropStrict {s u a b : ℝ} (hs : |s| ≤ 1) (hu : |u| ≤ 1)
    (lt : s < u) (down : b < a) : drop s a b < drop u a b := by
  rw [← sub_pos, dropDifference hs hu]
  exact div_pos (mul_pos (sub_pos.mpr lt) (sinh_pos_iff.mpr (sub_pos.mpr down)))
    (mul_pos (positive hs a) (positive hu a))

/-- Relative decrease of the height (the square root of the potential). -/
theorem heightStrict {s u a b : ℝ} (hs : |s| ≤ 1) (hu : |u| ≤ 1)
    (lt : s < u) (down : b < a) :
    1 - √(f s b / f s a) < 1 - √(f u b / f u a) := by
  have h := dropStrict hs hu lt down
  unfold drop at h
  exact sub_lt_sub_left (sqrt_lt_sqrt (div_pos (positive hu b) (positive hu a)).le
    (by linarith)) _

theorem radiusStrict {s u a b : ℝ} (hs : |s| ≤ 1) (hu : |u| ≤ 1)
    (lt : s < u) (down : b < a) (ps : 0 ≤ drop s a b) :
    √(drop s a b) < √(drop u a b) := sqrt_lt_sqrt ps (dropStrict hs hu lt down)

/-- No ordering of the two platform coordinates is required here. -/
theorem halfSpace {s : ℝ} (hs : |s| ≤ 1) (a b θ : ℝ) :
    f s b / f s a < θ ↔ s * (sinh b - θ * sinh a) < θ * cosh a - cosh b := by
  rw [div_lt_iff₀ (positive hs a)]
  unfold f
  constructor <;> intro h <;> linarith

theorem closedHalfSpace {s : ℝ} (hs : |s| ≤ 1) (a b θ : ℝ) :
    f s b / f s a ≤ θ ↔ s * (sinh b - θ * sinh a) ≤ θ * cosh a - cosh b := by
  rw [div_le_iff₀ (positive hs a)]
  unfold f
  constructor <;> intro h <;> linarith

theorem dropTest {s : ℝ} (hs : |s| ≤ 1) (a b d : ℝ) :
    d < drop s a b ↔ s * (sinh b - (1 - d) * sinh a) < (1 - d) * cosh a - cosh b := by
  rw [← halfSpace hs]
  unfold drop
  constructor <;> intro h <;> linarith

/-- A strict optical crossing test with an additive transition allowance. -/
theorem crossing {s : ℝ} (hs : |s| ≤ 1) (a b α ε : ℝ) :
    √(f s b / f s a) + ε < cos α ↔
      ε < cos α ∧ s * (sinh b - (cos α - ε) ^ 2 * sinh a) <
        (cos α - ε) ^ 2 * cosh a - cosh b := by
  rw [← halfSpace hs, ← lt_sub_iff_add_lt]
  have pos := div_pos (positive hs b) (positive hs a)
  have sq := sq_sqrt pos.le
  have nn := sqrt_nonneg (f s b / f s a)
  constructor
  · intro h
    exact ⟨by linarith, by nlinarith⟩
  rintro ⟨h, k⟩
  nlinarith

theorem invariant (s t : ℝ) : f s t ^ 2 - slope s t ^ 2 = 1 - s ^ 2 := by
  unfold f slope
  linear_combination (1 - s ^ 2) * cosh_sq_sub_sinh_sq t

theorem normalizedRange {s : ℝ} (hs : |s| ≤ 1) (t : ℝ) : |normalized s t| ≤ 1 := by
  unfold normalized
  rw [abs_div, abs_of_pos (positive hs t), div_le_iff₀ (positive hs t), one_mul]
  nlinarith [positive hs t, sq_abs (slope s t), invariant s t,
    pow_le_pow_left₀ (abs_nonneg s) hs 2, sq_abs s]

theorem midpoint (s x y : ℝ) :
    f s x - f s y = 2 * sinh ((x - y) / 2) * slope s ((x + y) / 2) := by
  have a : x = (x + y) / 2 + (x - y) / 2 := by ring
  have b : y = (x + y) / 2 - (x - y) / 2 := by ring
  conv_lhs =>
    lhs
    rw [a, f, cosh_add, sinh_add]
  conv_lhs =>
    rhs
    rw [b, f, cosh_sub, sinh_sub]
  unfold slope
  ring

theorem dropSign {s a b : ℝ} (hs : |s| ≤ 1) (down : b < a) :
    0 < drop s a b ↔ -tanh ((a + b) / 2) < s := by
  rw [drop, sub_pos, div_lt_iff₀ (positive hs a), one_mul, ← sub_pos, midpoint,
    mul_pos_iff_of_pos_left (mul_pos (by norm_num) (sinh_pos_iff.mpr (by linarith))),
    ← increasingAt, (derivative s _).deriv]

theorem normalizedDerivative {s : ℝ} (hs : |s| ≤ 1) (t : ℝ) :
    HasDerivAt (fun u => normalized u t) (1 / f s t ^ 2) s := by
  have a : HasDerivAt (fun u => slope u t) (cosh t) s := by
    have d := ((hasDerivAt_id' s).mul_const (cosh t)).const_add (sinh t)
    rw [one_mul] at d
    exact d
  have b : HasDerivAt (fun u => f u t) (sinh t) s := by
    have d := ((hasDerivAt_id' s).mul_const (sinh t)).const_add (cosh t)
    rw [one_mul] at d
    exact d
  have eq : cosh t * f s t - slope s t * sinh t = 1 := by
    unfold f slope
    linear_combination cosh_sq_sub_sinh_sq t
  have d := a.div b (positive hs t).ne'
  rw [eq] at d
  exact d

end RotationFloorMix
