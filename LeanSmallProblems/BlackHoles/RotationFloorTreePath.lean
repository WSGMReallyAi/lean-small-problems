module
public import LeanSmallProblems.BlackHoles.RotationFloorTreeWeight

/-! # Passing from ancestral costs to a bound for each leaf
See notes/rotation-tree.md for the continuous radial arguments.
-/
@[expose] public section
noncomputable section
namespace RotationFloorTreePath
open Real Finset Filter Topology

open RotationFloorTreeWeight

/-- Costs expressed as fractions in the original mass units, prior to
allocating the overhead shared by the block. -/
def branch (b : Bool) : ℝ := if b then (2 ^ 68 : ℝ)⁻¹ else (2 ^ 558 : ℝ)⁻¹

theorem bit (b : Bool) : price b ≤ (2 : ℝ)⁻¹ * branch b := by
  cases b
  · change (2 ^ 576 : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ * (2 ^ 558 : ℝ)⁻¹
    rw [← mul_inv, mul_comm, ← pow_succ]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))
  · norm_num [price, branch]

theorem path {n e : ℕ} (w : Fin n → Bool) {g : ℝ} (budget : e ≤ n)
    (paid : (2 ^ e : ℝ)⁻¹ * (∏ i, branch (w i)) ≤ g) :
    ∏ i, price (w i) ≤ g := by
  calc
    _ ≤ ∏ i, (2 : ℝ)⁻¹ * branch (w i) := by
      refine prod_le_prod₀ (fun i _ => ?_) (fun i _ => bit _)
      unfold price
      split <;> positivity
    _ = (2 ^ n : ℝ)⁻¹ * ∏ i, branch (w i) := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, inv_pow]
    _ ≤ _ := by
      apply le_trans _ paid
      refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => ?_)
      · exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) budget)
      · unfold branch
        split <;> positivity

def depth (s : ℕ) : ℕ := 1024 ^ (s + 1)

theorem overhead (s : ℕ) :
    165 + (s + 1) + 70 * (s + 1) + 48 * ∑ j ∈ range s, (depth j + 1) ≤ depth s := by
  induction s with
  | zero => norm_num [depth]
  | succ s ih =>
    rw [sum_range_succ, show depth (s + 1) = depth s * 1024 by unfold depth; rw [pow_succ]]
    omega

end RotationFloorTreePath
