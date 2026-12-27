module
public import LeanSmallProblems.BlackHoles.RotationWorkError
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # From a summable charge recurrence to an error bound on the output

The geometric bound is on the l1 norm of each term. It therefore gives
one error bound for all components together, with no factor of the
number of gauge fields. This works for either series in the paper.
-/
@[expose] public section
noncomputable section
namespace RotationWorkTail
open Finset Filter Topology

variable {ι : Type*} [Fintype ι] {u : ι → ℕ → ℝ} {g : ι → ℝ} {C r L : ℝ}

def approx (u : ι → ℕ → ℝ) (N : ℕ) (i : ι) := ∑ k ∈ range N, u i k

theorem tail (hs : ∀ i, HasSum (u i) (g i)) (hC : 0 ≤ C)
    (hr : 0 ≤ r) (h1 : r < 1) (hb : ∀ k, ∑ i, |u i k| ≤ C * r ^ k) (N : ℕ) :
    ∑ i, |approx u N i - g i| ≤ C * r ^ N / (1 - r) := by
  have ht : ∀ i, HasSum (fun n => u i (n + N)) (g i - approx u N i) :=
    fun i => (hasSum_nat_add_iff' N).mpr (hs i)
  have ha : Tendsto (fun s : Finset ℕ => ∑ i, |∑ n ∈ s, u i (n + N)|)
      atTop (𝓝 (∑ i, |approx u N i - g i|)) := by
    apply tendsto_finsetSum
    intro i _
    rw [abs_sub_comm]
    exact (ht i).abs
  have hm := (hasSum_geometric_of_lt_one hr h1).mul_left (C * r ^ N)
  rw [div_eq_mul_inv]
  refine le_of_tendsto ha (Eventually.of_forall fun s => ?_)
  calc
    _ ≤ ∑ i, ∑ n ∈ s, |u i (n + N)| :=
      sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ = ∑ n ∈ s, ∑ i, |u i (n + N)| := sum_comm
    _ ≤ ∑ n ∈ s, C * r ^ N * r ^ n := by
      apply sum_le_sum
      intro n _
      have h := hb (n + N)
      rwa [pow_add, mul_comm (r ^ n), ← mul_assoc] at h
    _ ≤ _ := by
      rw [← hm.tsum_eq]
      exact hm.summable.sum_le_tsum s (fun i _ => by positivity)

theorem certified (hs : ∀ i, HasSum (u i) (g i)) (hC : 0 ≤ C)
    (hr : 0 ≤ r) (h1 : r < 1) (hb : ∀ k, ∑ i, |u i k| ≤ C * r ^ k)
    (hg : ∀ i, 0 ≤ g i) (hL : 0 < L) (hm : L ≤ ∑ i, g i) (N : ℕ)
    (hN : C * r ^ N / (1 - r) < L) :
    0 < (∑ i, max (approx u N i) 0) ∧
    (∑ i, |max (approx u N i) 0 / (∑ j, max (approx u N j) 0) - g i / (∑ j, g j)|)
      ≤ 2 * (C * r ^ N / (1 - r)) / L :=
  RotationWorkError.normalize hg hL hm (tail hs hC hr h1 hb N) hN

end RotationWorkTail
