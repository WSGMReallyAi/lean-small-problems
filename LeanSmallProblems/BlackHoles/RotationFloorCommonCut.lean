module
public import LeanSmallProblems.BlackHoles.RotationFloorReset

/-! # Compatibility of multiple cuts along the same later trajectory
The logarithm of the same lapse factor appears at every partition
point. Optimizing each of the local energy estimates preserves a
single upper bound from the last reset.
-/
@[expose] public section
noncomputable section
namespace RotationFloorCommonCut
open Real Finset

theorem segment {x y r s A B : ℝ} (rs : r < s)
    (energy : ∀ l : ℝ, l * (y - x) ≤ B - A + l ^ 2 * (s - r)) :
    (y - x) ^ 2 / (4 * (s - r)) ≤ B - A := by
  have h := energy ((y - x) / (2 * (s - r)))
  have d := sub_pos.mpr rs
  field_simp at h ⊢
  linarith

theorem price {H J g u A : ℝ} (pj : 0 < J) (jh : J < H) (pa : 0 < A)
    (pg : 0 < g) (lo : 2 * J ≤ u) (hi : u ≤ 2 * H)
    (cost : 4 * H * A * g ≤ (2 * H - u) ^ 2) :
    log A ≤ log ((H - J) ^ 2 / (H * g)) := by
  have ph := pj.trans jh
  apply log_le_log pa
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [cost, pow_le_pow_left₀ (sub_nonneg.mpr hi)
    (show 2 * H - u ≤ 2 * (H - J) by linarith) 2]

theorem partition {x r A : ℕ → ℝ} {n : ℕ} {M : ℝ}
    (inc : StrictMono r) (start : 0 ≤ A 0)
    (energy : ∀ i < n, ∀ l : ℝ, l * (x (i + 1) - x i) ≤
      A (i + 1) - A i + l ^ 2 * (r (i + 1) - r i))
    (last : A n ≤ M) :
    (∑ i ∈ range n, (x (i + 1) - x i) ^ 2 / (4 * (r (i + 1) - r i))) ≤ M := by
  apply le_trans (b := ∑ i ∈ range n, (A (i + 1) - A i))
  · exact sum_le_sum fun i hi => segment (inc (Nat.lt_succ_self i)) (energy i (mem_range.mp hi))
  · rw [sum_range_sub A]
    linarith

/-- The synthetic cuts from AbstractCut choose u = H + J at T=e.
They cannot be samples of two common ordered branches. -/
theorem incompatible {a b j k : ℝ} (_lt : k < j)
    (amp : (a + j) - (a + k) < (b + j) - (b + k)) : False := by
  linarith

end RotationFloorCommonCut
