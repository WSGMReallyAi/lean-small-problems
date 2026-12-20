module
public import LeanSmallProblems.BlackHoles.RotationAxisSpread

/-! # Endpoint data in the gauge with vanishing horizontal translation constants -/
@[expose] public section
noncomputable section
namespace RotationAxisScattering

theorem product (m x y dx dy p q : ℝ)
    (hp : 2 * m * y * dx = p ^ 2) (hq : -2 * m * x * dy = q ^ 2) :
    2 * m * (dx * y + x * dy) = p ^ 2 - q ^ 2 := by linarith

theorem rate (a b l k : ℝ) (h : a + b = 2 * l) :
    -2 * a - (2 * b - k) = k - 4 * l := by linarith

theorem dilation (m d e u z : ℝ)
    (h : m * d = 2 * z ^ 2 + 2 * e) :
    -(e + u + 2 * z ^ 2) + m * d - (e - u) = 0 := by linarith

theorem strong {A p : ℝ} (hp : 1 < p) (ha : p ≤ A) :
    (p ^ 2 - 1) / (1 + p ^ 2) < A * (2 * p / (1 + p ^ 2)) := by
  field_simp
  nlinarith

theorem range {A p : ℝ} (ha : 1 < A) (hp : 1 < p) :
    1 + 2 * p / (1 + p ^ 2) < A * ((p ^ 2 - 1) / (1 + p ^ 2)) ↔
    (A + 1) / (A - 1) < p := by
  rw [div_lt_iff₀ (by linarith : 0 < A - 1)]
  have hx : (p + 1) * (A + 1) < (p + 1) * (p * (A - 1)) ↔ A + 1 < p * (A - 1) :=
    mul_lt_mul_iff_right₀ (by linarith)
  field_simp
  rw [← hx]
  constructor <;> intro h <;> linarith

/-- Four horizontal strokes, with the second magnetic level free. -/
theorem strokes (x y X Y d : ℝ) :
    let a := X - 1
    let b := d / 4 - y * (a - x)
    x + (a - x) + 1 = X ∧ y + (b - y) + (Y - b) = Y ∧
      4 * (y * (a - x) + b * 1) = d := by
  dsimp
  constructor
  · ring
  constructor <;> ring

end RotationAxisScattering
