module

public import LeanSmallProblems.Erdos677.CenterProbe
public import LeanSmallProblems.Erdos677.Period

/-!
# 用窗口中心近似连续乘积所需的精度
-/

@[expose] public section
namespace Erdos677.RowAccuracy
open Finset RatioGap Period

variable {a b d x y k T : ℕ}

lemma bernoulli (h : a + d = b) (k : ℕ) :
    b ^ k * b ≤ a ^ k * b + k * d * b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ha := Nat.pow_le_pow_left (show a ≤ b by omega) k
    rw [pow_succ,pow_succ]
    calc
      _ ≤ (a ^ k * b + k * d * b ^ k) * b := Nat.mul_le_mul_right _ ih
      _ = a ^ k * a * b + k * d * b ^ k * b + a ^ k * (d * b) := by rw [← h]; ring
      _ ≤ a ^ k * a * b + k * d * b ^ k * b + b ^ k * (d * b) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ ha) _
      _ = _ := by ring

lemma accuracy (h : a + d = b) (hb : (T + 1) * k * d < b) :
    T * b ^ k < (T + 1) * a ^ k := by
  have hp : 0 < b := by omega
  have he := Nat.mul_lt_mul_of_pos_right hb (pow_pos hp k)
  have hu := Nat.mul_le_mul_left (T + 1) (bernoulli h k)
  apply Nat.lt_of_mul_lt_mul_right (a := b)
  nlinarith only [hu,he]

theorem centers (hk : 0 < k) (hT : (T + 1) * k * (k - 1) ^ 2 < center x k ^ 2) :
    T * (center x k ^ k * prodI y k) <
      (T + 1) * (center y k ^ k * prodI x k) := by
  have he : 4 * (x + 1) * (x + k) + (k - 1) ^ 2 = center x k ^ 2 := by
    unfold center
    cases k with
    | zero => omega
    | succ k => rw [Nat.add_sub_cancel]; ring
  have hv := accuracy he hT
  have hx := (square_products x k).1
  have hy := (square_products y k).2
  have hp : 0 < prodI y k := by rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.lt_of_mul_lt_mul_left (a := 4 ^ k)
  calc
    _ = T * (T * (center x k ^ 2) ^ k) * (4 ^ k * prodI y k ^ 2) := by ring
    _ < (T + 1) * ((T + 1) * (4 * (x + 1) * (x + k)) ^ k) * (4 ^ k * prodI y k ^ 2) := by
      apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ T))
        (Nat.mul_lt_mul_of_pos_left hv (Nat.succ_pos _))
    _ ≤ (T + 1) * ((T + 1) * (4 ^ k * prodI x k ^ 2)) * (center y k ^ 2) ^ k :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hx)) hy
    _ = _ := by ring

lemma threshold (h : T ≤ x + k) (hh : k * (k - 1) ^ 2 ≤ 4 * x) :
    (T + 1) * k * (k - 1) ^ 2 < center x k ^ 2 := by
  unfold center
  calc
    _ ≤ (x + k + 1) * (k * (k - 1) ^ 2) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_succ h)
    _ ≤ (x + k + 1) * (4 * x) := Nat.mul_le_mul_left _ hh
    _ < _ := by nlinarith

end Erdos677.RowAccuracy
