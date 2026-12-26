module

public import LeanSmallProblems.Erdos677.RayBracket

/-!
# 任意非负目标的相邻有理数

从目标两侧的相邻整数开始。分母和不足 2T 时插入中项，
保留包含目标的左闭右开区间。每步至少增加一个单位的分母和，
且行列式始终为一。
-/

@[expose] public section
namespace Erdos677.Ray

structure Neighbors (r : ℝ) (T a b c d : ℕ) : Prop where
  hb : 0 < b
  hbt : b < 2 * T
  hd : 0 < d
  hdt : d < 2 * T
  hs : 2 * T ≤ b + d
  det : b * c = a * d + 1
  left : (a : ℝ) ≤ r * b
  right : r * d < c

variable {r : ℝ} {T : ℕ}

private theorem refine_neighbors {a b c d : ℕ} (hb : 0 < b) (hbt : b < 2 * T)
    (hd : 0 < d) (hdt : d < 2 * T) (det : b * c = a * d + 1)
    (left : (a : ℝ) ≤ r * b) (right : r * d < c) :
    ∃ a b c d, Neighbors r T a b c d := by
  by_cases hs : 2 * T ≤ b + d
  · exact ⟨a, b, c, d, hb, hbt, hd, hdt, hs, det, left, right⟩
  have ht : b + d < 2 * T := Nat.lt_of_not_ge hs
  rcases le_or_gt ((a + c : ℕ) : ℝ) (r * ↑(b + d : ℕ)) with h|h
  · refine refine_neighbors (Nat.add_pos_left hb d) ht hd hdt ?_ h right
    rw [add_mul, add_mul, det, mul_comm d c, add_right_comm]
  · refine refine_neighbors hb hbt (Nat.add_pos_left hb d) ht ?_ left h
    rw [mul_add, mul_add, det, mul_comm b a, add_assoc]
termination_by 2 * T - (b + d)
decreasing_by all_goals omega

theorem exists_neighbors (hr : 0 ≤ r) (ht : 0 < T) :
    ∃ a b c d, Neighbors r T a b c d := by
  have h : 1 < 2 * T := by omega
  refine refine_neighbors (a := ⌊r⌋₊) (c := ⌊r⌋₊ + 1) Nat.zero_lt_one h Nat.zero_lt_one h ?_ ?_ ?_
  · simp
  · simpa only [Nat.cast_one, mul_one] using Nat.floor_le hr
  · simpa only [Nat.cast_add, Nat.cast_one, mul_one] using Nat.lt_floor_add_one r

end Erdos677.Ray
