module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Reading nearby occupancy vectors on a simplex of clone counts

Center each coordinate's ordering on a chosen occupancy. A maximal
total rank has a rectangular separating test of low total cost.
-/

@[expose] public section
namespace HomColorSpread
open Finset

/-- Interleave the integers around c, leaving gaps at negative integers. -/
def rank (c k : ℕ) : ℕ := if k < c then 2 * (c - k) - 1 else 2 * (k - c)

theorem rank_injective (c : ℕ) : Function.Injective (rank c) := by
  intro i j eq
  unfold rank at eq
  split_ifs at eq <;> omega

theorem rank_bound (c k : ℕ) : rank c k ≤ 2 * (c - k + (k - c)) := by
  unfold rank
  split <;> omega

variable {ι : Type*}

/-- Predecessors of any value are bounded in number by its rank. -/
theorem fewer (c k : ℕ) (s : Finset ℕ) :
    (s.filter fun j => rank c j < rank c k).card ≤ rank c k := by
  exact (card_le_card_of_injOn (t := range (rank c k)) (rank c)
    (fun _ hi => mem_range.mpr (mem_filter.mp hi).2)
    (rank_injective c).injOn).trans (card_range _).le

/-- Select a nonzero coefficient index. A product test annihilating
earlier values in each coordinate kills every other support index. -/
theorem maximal_box [Fintype ι] (S : Finset (ι → ℕ)) (ne : S.Nonempty)
    (c : ι → ℕ) {B : ℕ}
    (cap : ∀ x ∈ S, (∑ i, (c i - x i + (x i - c i))) ≤ B) :
    ∃ x ∈ S, (∑ i, rank (c i) (x i)) ≤ 2 * B ∧
      ∀ y ∈ S, y ≠ x → ∃ i, rank (c i) (y i) < rank (c i) (x i) := by
  obtain ⟨x,hx,top⟩ := exists_max_image S (fun x => ∑ i, rank (c i) (x i)) ne
  refine ⟨x,hx,?_,?_⟩
  · calc
      _ ≤ ∑ i, 2 * (c i - x i + (x i - c i)) := sum_le_sum fun i _ => rank_bound _ _
      _ ≤ 2 * B := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (cap _ hx)
  intro y hy diff
  by_contra! ge
  obtain ⟨i,hi⟩ := Function.ne_iff.mp diff
  have lt : rank (c i) (x i) < rank (c i) (y i) :=
    lt_of_le_of_ne (ge i) (fun e => hi (rank_injective _ e.symm))
  exact (top y hy).not_gt (sum_lt_sum (fun j _ => ge j) ⟨i,mem_univ _,lt⟩)

/-- The same partial count determines the global scale up to twice
the error divided by the observed mass fraction. -/
theorem scale {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {u v a w m e : K} (pos : 0 ≤ a) (test : a ≤ w)
    (one : |m - u * w| ≤ e) (two : |m - v * w| ≤ e) :
    |u - v| * a ≤ 2 * e := by
  calc
    _ ≤ |u - v| * w := mul_le_mul_of_nonneg_left test (abs_nonneg _)
    _ = |(m - v * w) - (m - u * w)| := by
      rw [show m - v * w - (m - u * w) = (u - v) * w by ring, abs_mul,
        abs_of_nonneg (pos.trans test)]
    _ ≤ _ := (abs_sub _ _).trans (by linarith)

end HomColorSpread
