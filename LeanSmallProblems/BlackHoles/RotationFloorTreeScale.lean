module
public import LeanSmallProblems.BlackHoles.RotationFloorShells

/-! # A uniform certificate for all ancestral paths
See notes/rotation-tree.md for the continuous radial arguments.
-/
@[expose] public section
noncomputable section
namespace RotationFloorTreeScale
open Real Finset Filter Topology

def a : ℝ := 1 / 10 ^ 6

/-- Backward estimate for the zero orbit. Q and X are velocities in units
of the square root of the squared drop at this node. -/
theorem entry {X Q β δ Z : ℝ} (deficit : X + (1 - β) * (1 - 2 * δ) ≤ Q)
    (pb : 0 ≤ β) (pd : 0 ≤ δ) (shell : Q ^ 2 ≤ 1 + Z) :
    X ≤ β + 2 * δ + Z / 2 := by
  nlinarith [sq_nonneg (Q - 1)]

/-- Every branch entering a split node is allowed to have an entire
previous left subtree between this node and the chosen child. -/
theorem split {X Y δ Z : ℝ} (lo : 0 ≤ Y) (hi : Y ≤ 2 * a ^ 2) (ud : δ ≤ a ^ 4)
    (side : Z ≤ 2 * a ^ 6 + a * Y ^ 2)
    (step : X ≤ a ^ 2 + 2 * δ + Z / 2) : X ≤ 2 * a ^ 2 := by
  have q := pow_le_pow_left₀ lo hi 2
  norm_num [a] at *
  linarith

theorem middle {X Y δ Z : ℝ} (lo : 0 ≤ Y) (hi : Y ≤ 2 * a ^ 2) (ud : δ ≤ a ^ 5)
    (side : Z ≤ a * Y ^ 2)
    (step : X ≤ a ^ 4 + 2 * δ + Z / 2) : X ≤ 2 * a ^ 4 := by
  have q := pow_le_pow_left₀ lo hi 2
  norm_num [a] at *
  linarith

theorem left {X Y δ Z : ℝ} (lo : 0 ≤ Y) (hi : Y ≤ 2 * a ^ 4) (ud : δ ≤ a ^ 9)
    (side : Z ≤ a ^ 2 * Y ^ 2)
    (step : X ≤ a ^ 12 + 2 * δ + Z / 2) : X ≤ 3 * a ^ 9 := by
  have q := pow_le_pow_left₀ lo hi 2
  norm_num [a] at *
  linarith

theorem initial {X Y Z : ℝ} (lo : 0 ≤ Y) (hi : Y ≤ 2 * a ^ 2)
    (side : Z ≤ a * Y ^ 2) (step : X ≤ 2 * a ^ 3 + Z / 2) :
    X ≤ 5 / 2 * a ^ 3 := by
  have q := pow_le_pow_left₀ lo hi 2
  norm_num [a] at *
  linarith

/-- The late velocity bound is small enough on all types, including the
case when the target lies strictly below the middle child. -/
theorem rates :
    4 * max (2 * a ^ 2) (a ^ 5) ≤ a / 1000 ∧
    4 * max (2 * a ^ 4) (a ^ 5) ≤ a ^ 2 / 1000 ∧
    4 * max (3 * a ^ 9) (max (a ^ 10) (a ^ 7)) ≤ a ^ 6 / 1000 ∧
    4 * max (5 / 2 * a ^ 3) (a ^ 5) ≤ 10 * a ^ 3 := by
  norm_num [a, max_def]

/-- One step of the transfer, with losses 1/64 on a single node and
1/4 on a skipped subtree. -/
theorem costs :
    (2 ^ 68 : ℝ)⁻¹ ≤ a ^ 2 / 64 * (1 / 4) * a ∧
    (2 ^ 558 : ℝ)⁻¹ ≤ a ^ 2 / 64 * (a ^ 12 / 64) * (a ^ 4 / 64) * a ^ 9 ∧
    (2 ^ 70 : ℝ)⁻¹ ≤ a ^ 3 / 640 ∧
    (2 ^ 165 : ℝ)⁻¹ ≤ a ^ 8 / 32 := by
  rw [show 558 = 186 * 3 by norm_num, pow_mul]
  norm_num [a]

end RotationFloorTreeScale
