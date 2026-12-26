module
public import LeanSmallProblems.BlackHoles.RotationFloorDensity

/-! # Local oscillation tests and the critical partial sums
The first lemma converts a curvature witness into one for log(phi).
The counting corollary uses exponential moments above the rate a.
-/
@[expose] public section
noncomputable section
namespace RotationFloorWindowCount
open Real Filter Set Finset RotationFloorPacking

theorem logBend {P E v w : ℝ} (pos : 0 < P) (small : P ≤ 2 * E)
    (bend : 8 * (P * (w + v ^ 2)) ≤ -E) : w ≤ -(1 / 16) := by
  by_contra! h
  nlinarith only [small, bend, mul_lt_mul_of_pos_left h pos, mul_nonneg pos.le (sq_nonneg v)]

theorem threshold {H e m : ℕ → ℝ}
    (pos : ∀ i, 0 < H i) (decr : StrictAnti H) (mass : StrictAnti m)
    (cuts : ∀ i j, i < j → Nonempty (Cut (H i) (H j) (e i) (m i - m j)))
    {p a : ℝ} (na : 0 ≤ a) (hp : a / (1 + 2 * a) < p) (up : 2 * p < 1)
    (density : ∀ r : ℝ, a < r → Summable (fun i => exp (-r * e i))) :
    Summable (fun i => (m i - m (i + 1)) ^ p) := by
  have pp : 0 < p := lt_of_le_of_lt (by positivity) hp
  rw [div_lt_iff₀ (by positivity)] at hp
  have h : a * (1 - 2 * p) / p < 1 := (div_lt_one pp).mpr (by linarith)
  obtain ⟨s,lo,hi⟩ := exists_between h
  have pd : 0 < 1 - 2 * p := by linarith
  have ps : 0 ≤ s := le_trans (by positivity) lo.le
  exact RotationFloorDensity.test pos decr mass cuts ps hi pp up
    (density _ ((lt_div_iff₀ pd).mpr ((div_lt_iff₀ pp).mp lo)))

theorem logArea {H J : ℝ} (ph : 0 < H) (pj : 0 < J) :
    (H - J) / H ≤ log H - log J := by
  have h := log_le_sub_one_of_pos (div_pos pj ph)
  rw [log_div pj.ne' ph.ne'] at h
  rw [sub_div, div_self ph.ne']
  linarith

theorem critical {H e m : ℕ → ℝ} (pos : ∀ i, 0 < H i)
    (decr : StrictAnti H) (mass : Antitone m)
    (cuts : ∀ i, Nonempty (Cut (H i) (H (i + 1)) (e i) (m i - m (i + 1))))
    (n : ℕ) :
    (∑ i ∈ range n, exp (e i / 2) * √(m i - m (i + 1))) ≤
      2 * exp 1 * (log (H 0) - log (H n)) := by
  calc
    _ ≤ ∑ i ∈ range n, 2 * exp 1 * (log (H i) - log (H (i + 1))) := by
      refine sum_le_sum fun i _ => ?_
      let c := (cuts i).some
      have h := RotationFloorReset.pair (pos i) (decr (Nat.lt_succ_self i)).le
        (sub_nonneg.mpr (mass (Nat.le_succ i))) c.pos zero_le_one
        (by norm_num : (1 : ℝ) ≤ 2) c.range.1 c.range.2
        (RotationFloorReset.price (pos i) c.pos c.metric c.trial)
        (c.depth 1 zero_le_one) c.early
      norm_num at h
      apply le_trans _ (mul_le_mul_of_nonneg_left (logArea (pos i) (pos (i + 1)))
        (show 0 ≤ 2 * exp 1 by positivity))
      rw [← mul_div_assoc, le_div_iff₀ (pos i)]
      linarith
    _ = _ := by rw [← Finset.mul_sum, sum_range_sub' (fun i => log (H i))]

end RotationFloorWindowCount
