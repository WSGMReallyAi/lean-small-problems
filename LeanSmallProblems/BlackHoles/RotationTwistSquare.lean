module
public import LeanSmallProblems.BlackHoles.RotationAxisBarrier

/-! # Angular logarithms and the central variable in the rotating system -/
@[expose] public section
noncomputable section
namespace RotationTwistSquare

/-- One electric logarithm paired with the opposite magnetic derivative.
For the magnetic logarithm use the opposite sign of z. -/
theorem pair (g x q z : ℝ) (hg : 0 < g) :
    g * q ^ 2 + (2 * g * x ^ 2 / (1 + g * x ^ 2)) *
      ((2 - g) * q ^ 2 + 2 * z ^ 2) + 4 * g * x * z * q / (1 + g * x ^ 2) =
    g / (1 + g * x ^ 2) * (q + 2 * x * z) ^ 2 +
      (4 - g) * (g * x ^ 2 / (1 + g * x ^ 2)) * q ^ 2 := by
  have h : 0 < 1 + g * x ^ 2 := by positivity
  field_simp
  ring

theorem central (x y p q z u a b K : ℝ) :
    (a + b) * z + (q - y * b) * p + y * (a * p + 2 * z * q) -
    (p - x * a) * q - x * (b * q - 2 * z * p) -
    (a + b) * (z + y * p - x * q - (a + b) * u) + 2 * u * K =
    (a + b) ^ 2 * u + 2 * u * K +
    2 * (x * a * q - y * b * p + z * (x * p + y * q)) := by ring

theorem central_square (D h u K R : ℝ) :
    2 * (D - 2 * h * u) ^ 2 + 2 * u * (4 * h ^ 2 * u + 2 * u * K + 2 * R) =
      D ^ 2 + (D - 4 * h * u) ^ 2 + 4 * u ^ 2 * K + 4 * u * R := by ring

theorem central_log (D h u K R c : ℝ) (hc : 0 < c) :
    2 * (c - u ^ 2) / (c + u ^ 2) ^ 2 * (D - 2 * h * u) ^ 2 +
    2 * u / (c + u ^ 2) * (4 * h ^ 2 * u + 2 * u * K + 2 * R) =
    (4 * u ^ 2 * K + 4 * u * R) / (c + u ^ 2) +
    (c - u ^ 2) / (c * (c + u ^ 2)) * D ^ 2 +
    ((c - u ^ 2) * D - 4 * c * h * u) ^ 2 / (c * (c + u ^ 2) ^ 2) := by
  have hh : 0 < c + u ^ 2 := by positivity
  field_simp
  ring

/-- Exact cancellation for a pair of opposite roots in the null space.
Here z denotes twice the central derivative. -/
theorem null_gradient (g x y z : ℝ) (hg : 0 < g) :
    2 * g * x / (1 + g * x ^ 2) * (y * z - (1 - g * x ^ 2) * y * z / 2) +
    2 * g * y / (1 + g * y ^ 2) * (-x * z + (1 - g * y ^ 2) * x * z / 2) = 0 := by
  have h : 0 < 1 + g * x ^ 2 := by positivity
  have k : 0 < 1 + g * y ^ 2 := by positivity
  field_simp
  ring

/-- Again z denotes twice the central derivative. -/
theorem null_error (g x y z : ℝ) :
    ((1 - g * x ^ 2) * y * z / 2) * (-x * z) -
    ((1 - g * y ^ 2) * (-x * z) / 2) * (y * z) + z / 2 * (x * (y * z) + y * (-x * z)) =
      g / 2 * x * y * (x ^ 2 - y ^ 2) * z ^ 2 := by ring

end RotationTwistSquare
