module
public import LeanSmallProblems.BlackHoles.RotationFloorReset

/-! # Two drops and a common comparison scale
See notes/rotation-critical.md for the radial hypotheses and analytic steps.
-/
@[expose] public section
noncomputable section
namespace RotationFloorTriple
open Set Real Finset

/-- Data on the interval of q-length ρ/4 to the left of the earlier endpoint. -/
theorem entrance {V w q ρ : ℝ} (pr : 0 < ρ) (hw : 1 ≤ w)
    (lo : 1 + ρ ≤ V) (hi : w ≤ 1 + ρ / 4) (shell : q ^ 2 = V ^ 2 - w ^ 2) :
    ρ ≤ q ^ 2 := by
  nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ 1 + ρ) lo 2,
    pow_le_pow_left₀ (by linarith : 0 ≤ w) hi 2]

/-- Until the first later level 1-ρ/2, the limiting orbit pays for V. -/
theorem length {V U P : ℝ} (pv : 1 / 2 ≤ V) (pu : 0 ≤ U) (su : U ≤ 1 / 4)
    (pp : 0 ≤ P) (shell : V ^ 2 = U ^ 2 + P ^ 2) :
    1 + V ≤ 6 * P := by
  have h : V ≤ 2 * P := by nlinarith
  linarith

theorem reach {ρ Y W V f : ℝ} (pr : 0 < ρ) (hw : 1 ≤ W)
    (lo : W - ρ / 8 ≤ Y) (cost : f ≤ ρ / 4)
    (last : V = 1 - ρ / 2) : V < Y - f := by linarith

/-- Recover the mass bound from the three-point height estimate. -/
theorem transfer {A B C U H J X Y K : ℝ}
    (ph : 0 < H) (inc : H ≤ J) (py : 0 ≤ Y)
    (l : X * H ≤ A - B) (r : Y * J ≤ B - C)
    (drop : min (A - B) (B - C) ≤ K * U) :
    min X Y ≤ K * (U / H) := by
  rw [← mul_div_assoc, le_div_iff₀ ph, min_mul_of_nonneg _ _ ph.le]
  exact le_trans (min_le_min l ((mul_le_mul_of_nonneg_left inc py).trans r)) drop

/-- Two gaps starting at or beyond the same index cannot both be large. -/
theorem unique {a b c d x : ℝ} (bc : c ≤ b)
    (h : min (a - c) (c - d) ≤ x) (big : x < a - b) :
    c - d ≤ x := by
  exact (min_le_iff.mp h).resolve_left (by linarith)

end RotationFloorTriple
