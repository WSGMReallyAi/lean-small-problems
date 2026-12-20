module
public import LeanSmallProblems.BlackHoles.RotationAxisSpread

/-! # Exact elimination of the twist coordinate before and after variation -/
@[expose] public section
noncomputable section
namespace RotationAxisCenter

def gain (m i a h : ℝ) := (m * i + 2 * a) ^ 2 / (i + h) - m ^ 2 * i

theorem split {m i a h : ℝ} (hi : 0 < i + h) :
    gain m i a h = 4 * m * a - m ^ 2 * h + (2 * a - m * h) ^ 2 / (i + h) := by
  unfold gain
  field_simp
  ring

theorem enlarge {m i a h b : ℝ} (hi : 0 < i + h) (hb : 0 ≤ b) :
    gain m (i + b) a h ≤ gain m i a h := by
  rw [split (by linarith : 0 < i + b + h), split hi]
  exact add_le_add_right (div_le_div_of_nonneg_left (sq_nonneg _) hi (by linarith)) _

theorem cost (m r y : ℝ) (hr : 0 < r) :
    y ^ 2 / (4 * r) - (m * y - m ^ 2 * r) = (y - 2 * m * r) ^ 2 / (4 * r) := by
  field_simp
  ring

theorem contact (θ f g x y u v ε : ℝ) :
    θ + ε * (u - 4 * (g * x + y * v)) - 4 * ε ^ 2 * g * v =
    θ + ε * ((u - 4 * (f + y * v)) + 4 * (f - g * x)) -
      4 * ε ^ 2 * g * v := by ring

/-- Second coefficient of the normalized central square, using
θ = 2 m r, first variation b, second coefficient -4 F. -/
theorem second (m r b h F : ℝ) (hr : 0 < r) :
    (b ^ 2 - 8 * (2 * m * r) * F - 4 * h * (2 * (2 * m * r) * b) +
       8 * h ^ 2 * (2 * m * r) ^ 2) / (4 * r) =
    (b - 8 * m * r * h) ^ 2 / (4 * r) - 8 * m ^ 2 * r * h ^ 2 - 4 * m * F := by
  field_simp
  ring

theorem zero (i a : ℝ) : gain 0 i a 0 = 4 * a ^ 2 / i := by
  unfold gain
  ring

theorem drift (x y u v m : ℝ) :
    -4 * m * y * u = 2 * m * (x * v - y * u) - 2 * m * (x * v + y * u) := by
  ring

end RotationAxisCenter
