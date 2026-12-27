module
public import LeanSmallProblems.BlackHoles.RotationFloorShells

/-! # An upper moment bound, uniform in the depth of each block
See notes/rotation-tree.md for the continuous radial arguments.
-/
@[expose] public section
noncomputable section
namespace RotationFloorTreeUpper
open Real Finset Filter Topology

theorem contraction : (10 ^ 6 : ℝ)⁻¹ ^ ((1 : ℝ) / 64) < 13 / 16 ∧
    (13 / 16 : ℝ) + (13 / 16 : ℝ) ^ 9 ≤ 99 / 100 := by
  constructor
  · rw [← pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (64 : ℕ) ≠ 0),
      ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  · norm_num

/-- The weight of a genuine node is one. The two auxiliary nodes on
the left add at most two, and the children's costs contract. -/
theorem blocks {b : ℝ} (pb : 0 ≤ b) (hb : b + b ^ 9 ≤ 99 / 100)
    {F : ℕ → ℝ} (zero : F 0 ≤ 1)
    (step : ∀ n, F (n + 1) ≤ 3 + (b + b ^ 9) * F n) :
    ∀ n, F n ≤ 300 := by
  intro n
  induction n with
  | zero => linarith
  | succ n ih =>
    linarith only [step n, hb, mul_le_mul_of_nonneg_left ih
      (show 0 ≤ b + b ^ 9 by positivity)]

theorem sumAcross {Y : ℕ → ℝ} (pos : ∀ i, 0 ≤ Y i) (s : ℕ → ℕ)
    {r : ℝ} (pr : 0 ≤ r) (small : r < 1)
    (bound : ∀ n t : ℕ, (∑ i ∈ range t with s i = n, Y i) ≤ 301 * r ^ n) :
    Summable Y := by
  have sm := (summable_geometric_of_lt_one pr small).mul_left 301
  apply summable_of_sum_range_le pos (c := ∑' n : ℕ, 301 * r ^ n)
  intro t
  let A := (range t).image s
  have inside : ∀ i ∈ range t, s i ∈ A := fun i hi => mem_image_of_mem s hi
  rw [← sum_fiberwise_of_maps_to inside Y]
  exact (sum_le_sum (fun n _ => bound n t)).trans
    (sm.sum_le_tsum A (fun n _ => by positivity))

end RotationFloorTreeUpper
