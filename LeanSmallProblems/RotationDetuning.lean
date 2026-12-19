module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! # Elimination of a nearly critical second amplitude -/
@[expose] public section
namespace RotationDetuning

/-- Weights 1/8,1/8,1/4,1/2. Constant, first, second and third
moments of the two standardized columns. -/
theorem columns (a u e : ℝ) (ha : a ^ 2 = 2) (hu : u ^ 2 + e ^ 2 = 1) :
    let c₁ := 2 * u + e
    let c₂ := -2 * u + e
    (a + a - 2 * a) / 8 = 0 ∧
    (c₁ + c₂ + 2 * e - 4 * e) / 8 = 0 ∧
    (2 * a ^ 2 + 2 * (-a) ^ 2) / 8 = 1 ∧
    (c₁ ^ 2 + c₂ ^ 2 + 2 * e ^ 2 + 4 * (-e) ^ 2) / 8 = 1 ∧
    (a * c₁ + a * c₂ - 2 * a * e) / 8 = 0 ∧
    (2 * a ^ 3 + 2 * (-a) ^ 3) / 8 = 0 ∧
    (a ^ 2 * c₁ + a ^ 2 * c₂ + 2 * a ^ 2 * e) / 8 = e ∧
    (a * c₁ ^ 2 + a * c₂ ^ 2 - 2 * a * e ^ 2) / 8 = a * (1 - e ^ 2) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ring
  · ring
  · linear_combination ha / 2
  · linear_combination hu
  · ring
  · ring
  · linear_combination e / 2 * ha
  · linear_combination a * hu

/-- r and s are the second and third coefficients of the eliminated
coordinate. Stationarity cancels the unknown s in order five. -/
theorem eliminate (M A C K P W r s : ℝ) (_hm : M ≠ 0) (hr : 2 * M * r + A = 0) :
    M * r ^ 2 + A * r + K = K - A ^ 2 / (4 * M) ∧
    2 * M * r * s + A * s + C * r ^ 2 + P * r + W = C * r ^ 2 + P * r + W := by
  constructor
  · rw [eq_neg_of_add_eq_zero_right hr]
    field_simp
    ring
  · linear_combination s * hr

/-- Well-scaled formulas when M is of order e² and A is of order e. -/
theorem scaled (e m a c k p w : ℝ) (he : e ≠ 0) (hm : m ≠ 0) :
    let r := -(e * a) / (2 * (e ^ 2 * m))
    k - (e * a) ^ 2 / (4 * (e ^ 2 * m)) = k - a ^ 2 / (4 * m) ∧
    e ^ 2 * (c * r ^ 2 + p * r + w) =
      c * (-a / (2 * m)) ^ 2 + e * p * (-a / (2 * m)) + e ^ 2 * w := by
  dsimp only
  constructor <;> field_simp

theorem crossing (c E k : ℝ) (hc : c < 0) (hE : 0 < E) (hk : 0 < k) :
    let h := 9 * c ^ 2 / (8 * E * k)
    0 < h ∧ k - (3 * c) ^ 2 / (4 * (2 * E * h)) = 0 ∧
    0 < (9 * c ^ 2) / (8 * E * h ^ 2) := by
  have hh : 0 < 9 * c ^ 2 / (8 * E * k) :=
    div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hc.ne)) (by positivity)
  refine ⟨hh, ?_, div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hc.ne)) ?_⟩
  · have hcn := hc.ne
    field_simp
    ring
  exact mul_pos (by positivity) (sq_pos_of_ne_zero hh.ne')

theorem quintic_negative (a c m : ℝ) (ha : 0 < a) (hc : c < 0) (hm : 0 < m) :
    3 * c * a * (-(3 * c) / (2 * m)) ^ 2 < 0 := by
  have hn := mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 3) hc
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn ha)
    (sq_pos_of_ne_zero (div_ne_zero (neg_ne_zero.mpr hn.ne) (by positivity)))

theorem forbidden {b d c e : ℝ} (hc : c < 0) (hd : 0 < d)
    (he : |e| ≤ -c / 2 * b ^ 4) : d ≠ c * b ^ 4 + e := by
  linarith [le_abs_self e, mul_nonpos_of_nonpos_of_nonneg hc.le (show 0 ≤ b ^ 4 by positivity)]

end RotationDetuning
