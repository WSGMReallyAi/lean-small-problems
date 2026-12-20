module
public import LeanSmallProblems.BlackHoles.RotationDecision
public import Mathlib.Tactic.FieldSimp

/-! # Scalar identities for the coalescing charge branches -/
@[expose] public section
namespace RotationFourthFold

noncomputable def charge (a t : ℝ) := t ^ 3 * (a + t)

theorem minimum (a t : ℝ) :
    charge a t - charge a (-3 * a / 4) =
      (t + 3 * a / 4) ^ 2 * ((t - a / 4) ^ 2 + a ^ 2 / 8) := by
  unfold charge
  ring

theorem sharp (a : ℝ) : charge a (-3 * a / 4) = -27 * a ^ 4 / 256 := by
  unfold charge
  ring

theorem least (a t : ℝ) : -27 * a ^ 4 / 256 ≤ charge a t := by
  rw [← sharp, ← sub_nonneg, minimum]
  positivity

theorem rescale (a r x : ℝ) :
    charge (r * a) (r * x) = r ^ 4 * charge a x := by
  unfold charge
  ring

theorem translation (a b c t z : ℝ) (h : 3 * a + 4 * c * b = 0) :
    let y := b + (t - c) * z
    y ^ 3 * (a + t * y) - b ^ 3 * (a + t * b) =
      (t - c) ^ 2 * (4 * b ^ 3 * z + (3 * a * b + 6 * t * b ^ 2) * z ^ 2 +
      (a + 4 * t * b) * (t - c) * z ^ 3 + t * (t - c) ^ 2 * z ^ 4) := by
  dsimp
  have ha : a = -(4 * c * b) / 3 := by linarith
  rw [ha]
  ring

theorem zeros {a t : ℝ} : charge a t = 0 ↔ t = 0 ∨ t = -a := by
  simp only [charge, mul_eq_zero, pow_eq_zero_iff (by decide : 3 ≠ 0)]
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith

theorem box {r a t : ℝ} (h : |t| ≤ r) :
    |charge a t| ≤ |a| * r ^ 3 + r ^ 4 := by
  rw [charge, abs_mul, abs_pow]
  calc
    _ ≤ r ^ 3 * (|a| + r) :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h 3)
        ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) (by
          have := (abs_nonneg t).trans h
          positivity)
    _ = _ := by ring

end RotationFourthFold
