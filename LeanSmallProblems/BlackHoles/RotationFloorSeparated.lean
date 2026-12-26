module
public import LeanSmallProblems.BlackHoles.RotationFloorShells

/-! # Arbitrary positive powers along separated endpoints
See notes/rotation-critical.md for the radial hypotheses and analytic steps.
-/
@[expose] public section
noncomputable section
namespace RotationFloorSeparated
open Set Real Finset

open Filter Topology

theorem tail {m : ℕ → ℝ} {w b : ℝ} {i : ℕ} (lim : Tendsto m atTop (𝓝 w))
    (three : ∀ j, i + 1 < j → min (m i - m (i + 1)) (m (i + 1) - m j) ≤ b) :
    min (m i - m (i + 1)) (m (i + 1) - w) ≤ b := by
  apply le_of_tendsto (tendsto_const_nhds.min (tendsto_const_nhds.sub lim))
  exact (eventually_gt_atTop (i + 1)).mono three

theorem step {M N w b p : ℝ} (pp : 0 < p)
    (mn : N ≤ M) (nw : w ≤ N) (low : min (M - N) (N - w) ≤ b) :
    (M - N) ^ p ≤ b ^ p + ((M - w) ^ p - (N - w) ^ p) := by
  rcases min_le_iff.mp low with l|l
  · have a := rpow_le_rpow (sub_nonneg.mpr mn) l pp.le
    exact a.trans (le_add_of_nonneg_right (sub_nonneg.mpr
      (rpow_le_rpow (sub_nonneg.mpr nw) (show N - w ≤ M - w by linarith) pp.le)))
  · linarith [rpow_le_rpow (sub_nonneg.mpr nw) l pp.le,
      rpow_le_rpow (sub_nonneg.mpr mn) (show M - N ≤ M - w by linarith) pp.le]

theorem powers {m b : ℕ → ℝ} {w p : ℝ} (pp : 0 < p)
    (decr : Antitone m) (low : ∀ n, w ≤ m n) (lim : Tendsto m atTop (𝓝 w))
    (pb : ∀ n, 0 ≤ b n) (sb : Summable (fun n => (b n) ^ p))
    (three : ∀ i j, i + 1 < j → min (m i - m (i + 1)) (m (i + 1) - m j) ≤ b i) :
    Summable (fun i => (m i - m (i + 1)) ^ p) := by
  have dec := fun i => decr (Nat.le_succ i)
  apply summable_of_sum_range_le
    (fun i => rpow_nonneg (sub_nonneg.mpr (dec i)) p)
    (c := (∑' n, (b n) ^ p) + (m 0 - w) ^ p)
  intro n
  apply le_trans (sum_le_sum (s := range n) fun i _ =>
    step pp (dec i) (low _) (tail lim (three i)))
  rw [sum_add_distrib, sum_range_sub' (fun i => (m i - w) ^ p)]
  exact add_le_add (sb.sum_le_tsum _ (fun i _ => rpow_nonneg (pb i) p))
    (sub_le_self _ (rpow_nonneg (sub_nonneg.mpr (low n)) p))

theorem separated {m τ : ℕ → ℝ} {w p C δ : ℝ} (pp : 0 < p) (pc : 0 ≤ C)
    (pd : 0 < δ) (decr : Antitone m) (low : ∀ n, w ≤ m n)
    (lim : Tendsto m atTop (𝓝 w)) (space : ∀ i : ℕ, i * δ ≤ τ i)
    (three : ∀ i j, i + 1 < j →
      min (m i - m (i + 1)) (m (i + 1) - m j) ≤ C * exp (-τ i)) :
    Summable (fun i => (m i - m (i + 1)) ^ p) := by
  refine powers pp decr low lim (fun i => mul_nonneg pc (exp_pos _).le) ?_ three
  refine ((RotationFloorShells.geometric (mul_pos pd pp)).mul_left (C ^ p)).of_nonneg_of_le
    (fun i => rpow_nonneg (mul_nonneg pc (exp_pos _).le) p) ?_
  intro i
  rw [mul_rpow pc (exp_pos _).le, ← exp_mul]
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg pc _)
  rw [exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_right (space i) pp.le]

end RotationFloorSeparated
