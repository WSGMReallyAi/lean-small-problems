module
public import LeanSmallProblems.BlackHoles.RotationAxisPair

/-! # Separated second variations for balanced geodesics -/
@[expose] public section
noncomputable section
namespace RotationAxisIndex

/-- The second coefficient of the exponential weight times the electric square. -/
theorem expansion (p v a : ℝ) :
    v ^ 2 + (-2 * a) * (2 * p * v) + 2 * a ^ 2 * p ^ 2 =
      (v - 2 * a * p) ^ 2 - 2 * a ^ 2 * p ^ 2 := by ring

theorem radial (f g : ℝ) :
    (g - f / 2) ^ 2 = g ^ 2 - f * g + f ^ 2 / 4 := by ring

/-- Residual of the optimizing electric variation x = -b sech z. -/
theorem trial (b s t : ℝ) :
    b * s * t - t * (-b * s) - 2 * b * s * t = 0 := by ring

/-- A primitive in the variable t = tanh z, with dt / dz = s ^ 2. -/
def primitive (R t : ℝ) := t - (1 + 2 * R) * t ^ 3 / 3

theorem density {t s : ℝ} (h : t ^ 2 + s ^ 2 = 1) (R : ℝ) :
    (s ^ 2) ^ 2 - 2 * R * s ^ 2 * t ^ 2 = (1 - (1 + 2 * R) * t ^ 2) * s ^ 2 := by
  linear_combination s ^ 2 * h

theorem endpoints (R : ℝ) :
    primitive R 1 - primitive R (-1) = 4 * (1 - R) / 3 := by
  unfold primitive
  ring

theorem potential {t s R : ℝ} (h : t ^ 2 + s ^ 2 = 1) (hr : 1 ≤ R) :
    t ^ 2 + R * s ^ 2 ≤ R := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg t),
    congrArg (fun x : ℝ => R * x) h]

theorem cylinder {R k : ℝ} (hk : 0 < k) :
    0 ≤ k * (primitive R 1 - primitive R (-1)) ↔ R ≤ 1 := by
  rw [endpoints, mul_nonneg_iff_of_pos_left hk]
  constructor <;> intro h <;> linarith

theorem angular {R k : ℝ} (hk : 3 < 8 * k)
    (h : 0 ≤ k * (primitive R 1 - primitive R (-1)) + R / 2) :
    R ≤ 8 * k / (8 * k - 3) := by
  rw [endpoints] at h
  rw [le_div_iff₀ (by linarith : 0 < 8 * k - 3)]
  linarith

/-- Keep the optimal constant as a supremum of positive gains. -/
theorem scalar_test {ι : Type*} (A B : ι → ℝ) (R : ℝ) (hr : 0 < R)
    (ha : ∀ i, 0 < A i) :
    (∀ i, 0 ≤ A i - R * B i) ↔ ∀ i, B i / A i ≤ 1 / R := by
  simp only [div_le_div_iff₀ (ha _) hr]
  constructor <;> intro h i <;> specialize h i <;> linarith

theorem monotone {a b r R : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hle : r ≤ R)
    (h : 0 ≤ a - R * b) : 0 ≤ a - r * b := by
  rcases le_total 0 b with hb | hb
  · linarith [mul_le_mul_of_nonneg_right hle hb]
  · linarith [mul_nonpos_of_nonneg_of_nonpos hr hb]

/-- The three fixed signed couplings have transverse offsets 0 and ±3. -/
theorem three (p m v : ℝ) :
    (1 - p) * m + p / 2 * (m + 3 * v) + p / 2 * (m - 3 * v) = m ∧
    (1 - p) * m ^ 2 + p / 2 * (m + 3 * v) ^ 2 + p / 2 * (m - 3 * v) ^ 2 =
      m ^ 2 + 9 * p * v ^ 2 := by
  constructor <;> ring

theorem thresholds (p : ℝ) :
    (9 * p / 4 ≤ 1 ↔ p ≤ 4 / 9) ∧
    (9 * p / 4 ≤ 8 * 2 / (8 * 2 - 3) ↔ p ≤ 64 / 117) ∧
    (9 * p / 4 ≤ 1 + 1 / (8 * 2 ^ 2) ↔ p ≤ 11 / 24) := by
  constructor
  · constructor <;> intro h <;> linarith
  constructor <;> constructor <;> intro h <;> linarith

/-- A positive angular potential can absorb a small excess over the line threshold. -/
theorem absorb {A B J R c : ℝ} (h : B + J ≤ A) (hc : c * B ≤ J)
    (ha : 0 ≤ A) (hr : 0 ≤ R) (hr' : R ≤ 1 + c) :
    0 ≤ A - R * B := by
  apply monotone ha hr hr'
  linarith

theorem gain (s h d x V : ℝ) (hv : 0 ≤ V) :
    4 * s * h * d - 2 * s ^ 2 * h ^ 2 - d ^ 2 - V * x ^ 2 ≤
      2 * s ^ 2 * h ^ 2 := by
  linarith only [sq_nonneg (d - 2 * s * h), mul_nonneg hv (sq_nonneg x)]

end RotationAxisIndex
