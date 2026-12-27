module

public import LeanSmallProblems.FairFeeLoss

/-! A single optimum for the entire two-coefficient sufficient region. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

variable [Fintype I] [Fintype G] [Nonempty I]

theorem threshold (hu : ∀ j, StrictMono (u j)) (h : 0 < k)
    (s : Nat.card G < Nat.card I + k + best u k + slackUnit k (best u k)) :
    Solution u k := by
  obtain ⟨w,y⟩ := Gains.attained (k := k) hu
  apply (joint_rate u k w).test hu h
  · unfold slackUnit at s
    split at s <;> omega
  intro e
  unfold slackUnit at s
  split at s <;> omega

theorem affine {a' b' : ℝ} (hu : ∀ j, StrictMono (u j)) (h : 0 < k)
    (m : (Nat.card G : ℝ) ≤ a' * Nat.card I + b' * k)
    (s : (a' - 1) * Nat.card I + (b' - 1) * k <
      (best u k : ℝ) + slackUnit k (best u k)) : Solution u k := by
  apply threshold hu h
  have t : (Nat.card G : ℝ) < (Nat.card I : ℝ) + k + best u k +
      slackUnit k (best u k) := by linarith
  exact_mod_cast t

theorem twice (hu : ∀ j, StrictMono (u j)) (h : 0 < k)
    (m : Nat.card G ≤ Nat.card I + 2 * k)
    (s : Nat.card G ≤ Nat.card I + k + best u k) :
    ∃ X, Partitioned X ∧ Efficient u X ∧ UniformEF k u X := by
  apply threshold hu h
  unfold slackUnit
  split <;> omega

theorem gap (hu : ∀ j, StrictMono (u j)) (h : 0 < k)
    (m : Nat.card G ≤ Nat.card I + 2 * k) (n : ¬ Solution u k) :
    Nat.card I + k + best u k < Nat.card G ∧
    ∀ w : G → ℕ, Nat.card I + k + ∑ j, rate u k w j < Nat.card G + ∑ z, w z := by
  refine ⟨lt_of_not_ge fun b ↦ n (twice hu h m b),fun w ↦ ?_⟩
  exact lt_of_not_ge fun b ↦ n ((joint_rate u k w).twice hu h b m)

end FairMany.Fee
