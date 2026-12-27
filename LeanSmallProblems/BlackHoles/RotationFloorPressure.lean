module
public import LeanSmallProblems.BlackHoles.RotationFloorShells

/-! # A single contracting level detects summability
With a continuous multiplicative overhead, summability is open in the
positive exponent. A positive left boundary therefore forces divergence
and a uniform lower bound on each level.
-/
@[expose] public section
noncomputable section
namespace RotationFloorPressure
open Set Finset Filter Topology

/-- Comparing partial sums of lengths n and m+n avoids any divisibility
condition on the contracting shift. -/
theorem partialSum {z : ℕ → ℝ} {r : ℝ} {m : ℕ} (hz : ∀ n, 0 ≤ z n)
    (hr : r < 1) (step : ∀ n, z (m + n) ≤ r * z n) (n : ℕ) :
    ∑ i ∈ range n, z i ≤ (∑ i ∈ range m, z i) / (1 - r) := by
  have inc : ∑ i ∈ range n, z i ≤ ∑ i ∈ range (m + n), z i :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left n m)) (fun i _ _ => hz i)
  have h := sum_le_sum (s := range n) fun i _ => step i
  rw [← Finset.mul_sum] at h
  rw [sum_range_add] at inc
  rw [le_div_iff₀ (sub_pos.mpr hr)]
  linarith

/-- No monotonicity of the level sequence is required. -/
theorem contractIff {z : ℕ → ℝ} {c : ℝ} (hz : ∀ n, 0 ≤ z n)
    (split : ∀ m n, z (m + n) ≤ c * z m * z n) :
    Summable z ↔ ∃ m : ℕ, 0 < m ∧ c * z m < 1 := by
  constructor
  · intro h
    have small : ∀ᶠ m in atTop, c * z m < 1 :=
      (h.tendsto_atTop_zero.const_mul c).eventually
        (gt_mem_nhds (show c * 0 < 1 by simp))
    exact ((eventually_gt_atTop 0).and small).exists
  rintro ⟨m, _, hm⟩
  exact summable_of_sum_range_le hz (partialSum hz hm (split m))

/-- When the sequence is not summable even its zeroth level has to pay
at least the reciprocal of the overhead. -/
theorem levelBound {z : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hz : ∀ n, 0 ≤ z n)
    (split : ∀ m n, z (m + n) ≤ c * z m * z n)
    (diverges : ¬ Summable z) (m : ℕ) : 1 / c ≤ z m := by
  have lb : ∀ k : ℕ, 0 < k → 1 ≤ c * z k := by
    intro k pk
    exact le_of_not_gt fun h => diverges ((contractIff hz split).mpr ⟨k, pk, h⟩)
  rw [div_le_iff₀ hc, mul_comm]
  rcases Nat.eq_zero_or_pos m with h|h
  · subst m
    have pos : 0 < z 1 := pos_of_mul_pos_right (zero_lt_one.trans_le (lb 1 Nat.one_pos)) hc.le
    have b := split 0 1
    rw [zero_add] at b
    exact le_of_mul_le_mul_right (by simpa using b : 1 * z 1 ≤ c * z 0 * z 1) pos
  exact lb m h

variable {Z : ℝ → ℕ → ℝ} {C : ℝ → ℝ}

theorem openExponents (hc : ContinuousOn C (Ioi 0))
    (cont : ∀ n, ContinuousOn (fun p => Z p n) (Ioi 0))
    (hz : ∀ p, 0 < p → ∀ n, 0 ≤ Z p n)
    (split : ∀ p, 0 < p → ∀ m n, Z p (m + n) ≤ C p * Z p m * Z p n) :
    IsOpen {p : ℝ | 0 < p ∧ Summable (Z p)} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨hp, hs⟩
  obtain ⟨m, pm, hit⟩ := (contractIff (hz p hp) (split p hp)).mp hs
  have pos := Ioi_mem_nhds hp
  have h : ContinuousAt (fun q => C q * Z q m) p :=
    (hc.continuousAt pos).mul ((cont m).continuousAt pos)
  have nearby : ∀ᶠ q in 𝓝 p, C q * Z q m < 1 := h.eventually (gt_mem_nhds hit)
  exact Filter.mem_of_superset (inter_mem pos nearby) fun q hq =>
    ⟨hq.1, (contractIff (hz q hq.1) (split q hq.1)).mpr ⟨m, pm, hq.2⟩⟩

theorem critical {p : ℝ} (hp : 0 < p) (hc : ContinuousOn C (Ioi 0))
    (cont : ∀ n, ContinuousOn (fun q => Z q n) (Ioi 0))
    (hz : ∀ q, 0 < q → ∀ n, 0 ≤ Z q n)
    (split : ∀ q, 0 < q → ∀ m n, Z q (m + n) ≤ C q * Z q m * Z q n)
    (below : ∀ q, 0 < q → q < p → ¬ Summable (Z q)) :
    ¬ Summable (Z p) := by
  intro hs
  obtain ⟨r, pr, sub⟩ := Metric.isOpen_iff.mp (openExponents hc cont hz split) p ⟨hp, hs⟩
  have hit : p - r / 2 ∈ Metric.ball p r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact below _ (sub hit).1 (by linarith) (sub hit).2

theorem criticalLower {p : ℝ} (hp : 0 < p) (pc : 0 < C p)
    (hc : ContinuousOn C (Ioi 0)) (cont : ∀ n, ContinuousOn (fun q => Z q n) (Ioi 0))
    (hz : ∀ q, 0 < q → ∀ n, 0 ≤ Z q n)
    (split : ∀ q, 0 < q → ∀ m n, Z q (m + n) ≤ C q * Z q m * Z q n)
    (below : ∀ q, 0 < q → q < p → ¬ Summable (Z q)) (n : ℕ) :
    1 / C p ≤ Z p n :=
  levelBound pc (hz p hp) (split p hp) (critical hp hc cont hz split below) n

end RotationFloorPressure
