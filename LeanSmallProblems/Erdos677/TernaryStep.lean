module

public import LeanSmallProblems.Erdos677.ReturnFirst

/-!
# 三进制去掉一位时的精确修正

把连续两项 (3j + 1)(3j + 2) 配对。先在自然数中消去 3 的倍数，
再到模 81 的环中消去单位。对任意长度参数 l 都成立。
-/

@[expose] public section
namespace Erdos677.TernaryStep
open Finset

def bin (k y : ℕ) := (y + k).choose k
def C (k y : ℕ) : ZMod 81 := bin k y
def pair (j : ℕ) := (3 * j + 1) * (3 * j + 2)
def R (l m : ZMod 81) := 1 + 45 * l * m * (m + l)

lemma one (k y : ℕ) : bin k (y + 1) * (y + 1) = bin k y * (y + k + 1) := by
  have h := Nat.choose_mul_succ_eq (y + k) k
  unfold bin
  rw [show y + k + 1 - k = y + 1 by omega] at h
  rw [show y + 1 + k = y + k + 1 by omega, h]

lemma two (l m : ℕ) : bin (3 * l) (3 * m + 2) * pair m = bin (3 * l) (3 * m) * pair (m + l) := by
  unfold pair
  rw [show 3 * m + 2 = 3 * m + 1 + 1 by omega, mul_comm (3 * m + 1) (3 * m + 1 + 1), ← mul_assoc,
    one, mul_right_comm _ _ (3 * m + 1), one]
  ring

lemma strip (l m : ℕ) :
    bin (3 * l) (3 * m) * (∏ j ∈ range m, pair j) =
    bin l m * (∏ j ∈ range m, pair (j + l)) := by
  induction m with
  | zero => simp [bin]
  | succ m ih =>
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 3 * (m + 1) by positivity)
    rw [prod_range_succ, prod_range_succ]
    have he : bin (3 * l) (3 * (m + 1)) * (3 * (m + 1)) =
        bin (3 * l) (3 * m + 2) * (3 * (m + l + 1)) := by
      rw [show 3 * (m + 1) = 3 * m + 2 + 1 by omega, one,
        show 3 * m + 2 + 3 * l + 1 = 3 * (m + l + 1) by omega]
    calc
      _ = (bin (3 * l) (3 * (m + 1)) * (3 * (m + 1))) * pair m * (∏ j ∈ range m, pair j) := by ring
      _ = (bin (3 * l) (3 * m + 2) * pair m) * (∏ j ∈ range m, pair j) * (3 * (m + l + 1)) := by
        rw [he]; ring
      _ = (bin (3 * l) (3 * m) * (∏ j ∈ range m, pair j)) * pair (m + l) * (3 * (m + l + 1)) := by
        rw [two]; ring
      _ = (bin l m * (m + l + 1)) * (∏ j ∈ range m, pair (j + l)) * pair (m + l) * 3 := by
        rw [ih]; ring
      _ = _ := by rw [← one]; ring

lemma unit (j : ℕ) : IsUnit (pair j : ZMod 81) := by
  refine IsUnit.of_mul_eq_one (41 - 63 * (j:ZMod 81) * (j + 1)) ?_
  unfold pair
  push_cast
  ring_nf
  reduce_mod_char

lemma correction (l m : ℕ) :
    (∏ j ∈ range m, (pair (j + l) : ZMod 81)) =
      R l m * ∏ j ∈ range m, (pair j : ZMod 81) := by
  induction m with
  | zero => simp [R]
  | succ m ih =>
    rw [prod_range_succ, prod_range_succ, ih, mul_right_comm, mul_comm _ (pair m : ZMod 81),
      ← mul_assoc]
    congr 1
    unfold R pair
    push_cast
    ring_nf
    reduce_mod_char

theorem zero (l m : ℕ) : C (3 * l) (3 * m) = C l m * R l m := by
  have h := congrArg (Nat.cast : ℕ → ZMod 81) (strip l m)
  simp only [Nat.cast_mul, Nat.cast_prod, correction, ← mul_assoc] at h
  have hu : IsUnit (∏ j ∈ range m, (pair j : ZMod 81)) := by
    clear h
    induction m with
    | zero => simp
    | succ m ih => rw [prod_range_succ]; exact ih.mul (unit _)
  exact hu.mul_right_cancel h

theorem last (l m : ℕ) : C (3 * l) (3 * m + 2) = C l m * R l (m + 1) := by
  have h := congrArg (Nat.cast : ℕ → ZMod 81) (two l m)
  simp only [Nat.cast_mul] at h
  change C (3 * l) (3 * m + 2) * ↑(pair m) = C (3 * l) (3 * m) * ↑(pair (m + l)) at h
  rw [zero] at h
  apply (unit m).mul_right_cancel
  rw [h, mul_assoc, mul_assoc]
  congr 1
  unfold R pair
  push_cast
  ring_nf
  reduce_mod_char

theorem middle (l m : ℕ) : C (3 * l) (3 * m + 1) =
    C l m * (R l m * (1 + 3 * l * (1 - 3 * m + 9 * m ^ 2 - 27 * m ^ 3))) := by
  have h := congrArg (Nat.cast : ℕ → ZMod 81) (one (3 * l) (3 * m))
  have hv : (3 * (m:ZMod 81) + 1) * (1 - 3 * m + 9 * m ^ 2 - 27 * m ^ 3) = 1 := by
    ring_nf
    reduce_mod_char
  rw [Nat.cast_mul, Nat.cast_mul] at h
  change C (3 * l) (3 * m + 1) * ↑(3 * m + 1 : ℕ) =
    C (3 * l) (3 * m) * ↑(3 * m + 3 * l + 1 : ℕ) at h
  rw [zero] at h
  push_cast at h
  rw [show (3 * (m:ZMod 81) + 3 * l + 1) = (3 * m + 1) + 3 * l by ring] at h
  rw [← mul_assoc, mul_add, mul_one]
  linear_combination (1 - 3 * (m:ZMod 81) + 9 * m ^ 2 - 27 * m ^ 3) * h +
    (C l m * R l m - C (3 * l) (3 * m + 1)) * hv

end Erdos677.TernaryStep
