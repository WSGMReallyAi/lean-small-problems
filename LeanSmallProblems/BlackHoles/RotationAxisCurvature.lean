module
public import LeanSmallProblems.BlackHoles.RotationRodBalance

/-! # Sectional curvature in the solvable frame. Positive Q means nonpositive curvature. -/
@[expose] public section
noncomputable section
namespace RotationAxisCurvature

/-- Horizontal components of the Levi-Civita product acting on one label.
The scalar covectors evaluate to h-l and h+l. -/
def leftX (x y t h l n s : ℝ) := -(h - l) * x + t * n + s * y
def leftY (x y t h l m s : ℝ) := -(h + l) * y - t * m - s * x

def horizontal (h k l r x y m n t s : ℝ) :=
  let A := (h - l) * m - (k - r) * x
  let D := (h + l) * n - (k + r) * y
  leftX x y t h l y t * leftX m n s k r n s +
    leftY x y t h l x t * leftY m n s k r m s -
    leftX m n s h l y t * leftX x y t k r n s -
    leftY m n s h l x t * leftY x y t k r m s +
    A * (A - (y * s - n * t)) + D * (D + (x * s - m * t))

/-- The Cartan inner products with the central root have already supplied
twice the two central minors. -/
theorem horizontal_block (h k l r x y m n t s : ℝ) :
    horizontal h k l r x y m n t s +
      2 * ((y * s - n * t) ^ 2 + (x * s - m * t) ^ 2) =
      ((h - l) * m - (k - r) * x - (y * s - n * t)) ^ 2 +
      ((h + l) * n - (k + r) * y + (x * s - m * t)) ^ 2 -
      4 * (h * s - k * t) * (x * n - y * m) := by
  unfold horizontal leftX leftY
  ring

/-- The last term on the left comes from the sum over the horizontal labels. -/
theorem central_block (h k t s ω : ℝ) :
    (-2 * h * t) * (-2 * k * s) - (-2 * h * s - ω) * (-2 * k * t + ω) +
    2 * (h * s - k * t + ω) * (2 * (h * s - k * t) + ω) -
    4 * (h * s - k * t) * ω =
      (2 * (h * s - k * t) + ω) ^ 2 + 2 * ω ^ 2 := by ring

theorem cartan_pair (g x y m n : ℝ) :
    g * (x ^ 2 * n ^ 2 + y ^ 2 * m ^ 2 - 2 * x * m * y * n) =
      g * (x * n - y * m) ^ 2 := by ring

/-- One row tested by a plane which also uses the central direction. -/
theorem single_plane (a c : ℝ) (hc : 2 * c ^ 2 = 1) :
    horizontal c 0 0 0 1 0 0 1 0 (-c) + 2 * c ^ 2 +
      0 - (-2 * c * (-c) - 1) * 1 +
      2 * (c * (-c) + 1) * (2 * (c * (-c)) + 1) + (1 - a) = 3 - a := by
  unfold horizontal leftX leftY
  linear_combination (2 * c ^ 2 - 1) * hc

theorem one_label (a C d L R : ℝ) (ha : a ≤ 3) :
    0 ≤ L ^ 2 + R ^ 2 + (2 * C + d) ^ 2 + 2 * d ^ 2 + (1 - a) * d ^ 2 := by
  linarith [sq_nonneg L, sq_nonneg R, sq_nonneg (2 * C + d),
    mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg d)]

theorem pair_planes (g : ℝ) :
    (0 ≤ 1 + g ∧ 0 ≤ 1 - g) ↔ |g| ≤ 1 := by
  rw [abs_le]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

end RotationAxisCurvature
