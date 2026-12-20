module
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith

/-! # The power saving across one heavy-path decomposition -/
@[expose] public section
namespace HomBudget
open Finset

/-- A bound by an affine expression suffices even for tiny subtrees. -/
theorem loss {x δ : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ δ) (hu : δ ≤ 1) :
    x ^ (1 - δ) ≤ x + δ := by
  have h := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hu) hd hx
    (show (0:ℝ) ≤ 1 by norm_num) (by ring)
  rw [Real.one_rpow,mul_one,mul_one] at h
  nlinarith [mul_nonneg hd hx]

/-- x is the size of one child divided by the size of its parent, r is
the number of equally sized siblings including itself, and l is the log
of the local support. W bounds the sum of the children's potentials.
Here B bounds W/l, q is the slack at exponent one. -/
theorem aggregate {I : Type*} (s : Finset I) (x r l W : I → ℝ) (A B q δ L : ℝ)
    (hA : 0 ≤ A) (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (slack : 0 ≤ 1 - q + δ * B) (rate : δ * B ≤ q / 2)
    (nonneg : ∀ i ∈ s, 0 ≤ x i ∧ 0 ≤ W i)
    (crude : ∀ i ∈ s, W i ≤ B * l i)
    (localBound : ∀ i ∈ s, x i * W i ≤ A * (x i * r i) + (1 - q) * l i)
    (mass : ∑ i ∈ s, x i * r i ≤ 1) (logs : ∑ i ∈ s, l i ≤ L) (hL : 0 ≤ L) :
    ∑ i ∈ s, x i ^ (1 - δ) * W i ≤ A + L - q / 2 * L := by
  calc
    _ ≤ ∑ i ∈ s, (A * (x i * r i) + (1 - q + δ * B) * l i) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hx,hw⟩ := nonneg i hi
      have h := mul_le_mul_of_nonneg_right (loss hx hd hu) hw
      have b := mul_le_mul_of_nonneg_left (crude i hi) hd
      linarith [localBound i hi]
    _ = A * (∑ i ∈ s, x i * r i) + (1 - q + δ * B) * (∑ i ∈ s, l i) := by
      rw [sum_add_distrib,mul_sum,mul_sum]
    _ ≤ A * 1 + (1 - q + δ * B) * L :=
      add_le_add (mul_le_mul_of_nonneg_left mass hA) (mul_le_mul_of_nonneg_left logs slack)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right rate hL]

/-- F is the logarithmic loss for ordering a multiset. The first case
saves one child test, the second uses the full-shadow support bound. -/
theorem symmetric {A q r x l W F k : ℝ}
    (ha : 0 ≤ A) (hl : 0 ≤ l) (hx : 0 ≤ x) (mass : x * r ≤ 1)
    (hq : q ≤ 1) (small : 1 ≤ r * (1 - q))
    (count : W ≤ k * A + l + F)
    (cases' : (k + 1 ≤ r ∧ F ≤ A) ∨ (k = r ∧ l + F ≤ r * (1 - q) * l)) :
    x * W ≤ A * (x * r) + (1 - q) * l := by
  have h : W ≤ r * A + r * (1 - q) * l := by
    rcases cases' with ⟨hk,hF⟩|⟨hk,hF⟩
    · linarith [mul_le_mul_of_nonneg_right small hl, mul_le_mul_of_nonneg_right hk ha]
    · rw [hk] at count
      linarith
  have hb := mul_le_mul_of_nonneg_right mass (mul_nonneg (sub_nonneg.mpr hq) hl)
  linarith [mul_le_mul_of_nonneg_left h hx]

end HomBudget
