module
public import LeanSmallProblems.BlackHoles.RotationFloorReset

/-! # A mandatory cost for a marked critical endpoint
See notes/rotation-chord.md for the radial hypotheses and analytic steps.
-/
@[expose] public section
noncomputable section
namespace RotationFloorCharge
open Set Real Finset

/-- If the bad part of the distortion is small, the reset must fail.
The constant 16/125 is strictly above the limiting 1/8. -/
theorem mandatory {d L bad x : ℝ} (hd : 1 / 4 ≤ d) (ud : d ≤ 21 / 50)
    (small : L ≤ 13 / 20 * (1 / 4) + 51 / 50 * (d - 1 / 4) + bad)
    (gap : x = d * exp (-L))
    (reset : x ≤ 16 / 125 * (1 + d) ^ 2) : 1 / 100 < bad := by
  by_contra! h
  have l : L ≤ 51 / 50 * d - 2 / 25 := by linarith
  have b := mul_le_mul_of_nonneg_left (show 27 / 25 - 51 / 50 * d ≤ exp (-L) by
    linarith [Real.add_one_le_exp (-L)]) (show 0 ≤ d by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr ud)]

/-- Retain only the final interval carrying the required cost. The
total distortion on that interval is bounded independently of the past. -/
theorem retained {d L : ℝ} (hd : d ≤ 21 / 50)
    (cap : L ≤ 51 / 50 * d + 1 / 100) : L ≤ 1 := by linarith

/-- Compare on the retained intervals. Monotonicity of the ratio
alone would give the opposite direction when propagated backwards. -/
theorem adjacent {a b x y L M s i j : ℝ} (px : 1 / 4 ≤ x) (py : y ≤ 21 / 50)
    (hL : L ≤ 1) (hM : 0 ≤ M) (sep : i + 4 ≤ j)
    (ha : a = x * exp (s - i - L)) (hb : b = y * exp (s - j - M)) :
    2 * b ≤ a := by
  have h : exp (s - j - M + 3) ≤ exp (s - i - L) := exp_le_exp.mpr (by linarith)
  rw [exp_add] at h
  have l := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 3) (exp_pos (s - j - M)).le
  rw [ha, hb]
  nlinarith only [h, l, exp_pos (s - j - M),
    mul_le_mul_of_nonneg_right py (exp_pos (s - j - M)).le,
    mul_le_mul_of_nonneg_right px (exp_pos (s - i - L)).le]

theorem budget {z L : ℕ → ℝ} {n : ℕ} {b : ℝ} (pos : 0 < b)
    (start : 2 * z 0 ≤ b)
    (ord : ∀ i < n, 2 * z (i + 1) ≤ z i)
    (last : 0 ≤ z n)
    (price : ∀ i < n, L i ≤ 3 * z i / b) :
    ∑ i ∈ range n, L i ≤ 3 := by
  calc
    _ ≤ ∑ i ∈ range n, (6 * z i / b - 6 * z (i + 1) / b) := by
      refine sum_le_sum fun i hi => (price i (mem_range.mp hi)).trans ?_
      rw [← sub_div, div_le_div_iff_of_pos_right pos]
      linarith [ord i (mem_range.mp hi)]
    _ ≤ _ := by
      rw [sum_range_sub' (fun i => 6 * z i / b), ← sub_div, div_le_iff₀ pos]
      linarith

/-- A nonnegative integrated budget controls any number of marks. -/
theorem count {n : ℕ} {L : ℕ → ℝ} {F K : ℝ} (total : ∑ i ∈ range n, L i ≤ K * F)
    (cost : ∀ i < n, 1 / 100 ≤ L i) : (n : ℝ) ≤ 100 * K * F := by
  have h : ∑ _i ∈ range n, (1 : ℝ) / 100 ≤ K * F :=
    (sum_le_sum fun i hi => cost i (mem_range.mp hi)).trans total
  simp at h
  linarith

end RotationFloorCharge
