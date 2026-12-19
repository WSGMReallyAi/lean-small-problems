module
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The projected coordinate square on a weighted hyperplane -/
@[expose] public section
namespace RotationSimplex
open Finset

/-- All coordinates in a fiber of the same monic quadratic take at most
two values. In the reduced equation w is the positive radial shift. -/
theorem two_values {x y w : ℝ} (he : x ^ 2 + w * x = y ^ 2 + w * y) :
    x = y ∨ x + y = -w := by
  have h : (x - y) * (x + y + w) = 0 := by linarith
  rcases mul_eq_zero.mp h with h | h
  · left; linarith
  · right; linarith

/-- p is the weight of the negative coordinates. -/
theorem minority {p u v w : ℝ} (h : p * u + (1 - p) * v = 0)
    (he : u + v = -w) (hu : u < v) (hw : 0 < w) :
    p < 1 / 2 ∧ u = -(1 - p) * (v - u) ∧ v = p * (v - u) := by
  refine ⟨?_, by linarith, by linarith⟩
  by_contra! hh
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hu.le)]

/-- The radial eigenvalue on a small nonzero solution is negative. -/
theorem signs {p d t a : ℝ} (hd : 0 < d)
    (hs : t + a * d ^ 2 = (1 - 2 * p) * d)
    (hsmall : 2 * a * d < 1 - 2 * p) :
    2 * (-(1 - p) * d) + (t + a * d ^ 2) = -d ∧
    2 * (p * d) + (t + a * d ^ 2) = d ∧
    -(1 - 2 * p) * d + 2 * a * d ^ 2 < 0 := by
  refine ⟨by linarith, by linarith, ?_⟩
  linarith [mul_lt_mul_of_pos_right hsmall hd]

/-- Cancellation at a balanced sign vector. This is used to bound the
radial projection of the quadratic term by a second-order error. -/
theorem sign_remainder {x s : ℝ} (hs : s ^ 2 = 1) :
    x ^ 3 - 3 * x + 2 * s = (x - s) ^ 2 * (x + 2 * s) := by
  linear_combination (3 * x - 2 * s) * hs

/-- Alternating count of subsets of size at most k among n+1 elements. -/
theorem degree_sum (n k : ℕ) :
    (∑ j ∈ range (k + 1), (-1 : ℤ) ^ j * (n + 1).choose j) =
      (-1 : ℤ) ^ k * n.choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ n k, Nat.cast_add, pow_succ]
    ring

theorem nonzero (n k : ℕ) (hk : k ≤ n) :
    (∑ j ∈ range (k + 1), (-1 : ℤ) ^ j * (n + 1).choose j) ≠ 0 := by
  rw [degree_sum]
  exact mul_ne_zero (pow_ne_zero _ (by decide)) (by exact_mod_cast (Nat.choose_pos hk).ne')

/-- If one field carries more than half the charge square, a coordinate
of the projected square has a definite sign on the weighted hyperplane. -/
theorem heavy {ι : Type*} [Fintype ι] (p x : ι → ℝ) (k : ι)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) (hx : ∑ i, p i * x i = 0)
    (hk : 1 / 2 < p k) (hn : 0 < ∑ i, p i * x i ^ 2) :
    x k ^ 2 < ∑ i, p i * x i ^ 2 := by
  have h := Finset.single_le_sum (f := fun i => p i * (x i + x k) ^ 2)
    (fun i _ => mul_nonneg (hp i) (sq_nonneg _)) (Finset.mem_univ k)
  have he : (∑ i, p i * (x i + x k) ^ 2) = (∑ i, p i * x i ^ 2) + x k ^ 2 := by
    simp_rw [show ∀ i, p i * (x i + x k) ^ 2 =
      p i * x i ^ 2 + p i * x i * (2 * x k) + p i * x k ^ 2 from fun i => by ring]
    rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ht, hx]
    ring
  rw [he] at h
  by_contra! hh
  linarith [mul_pos (sub_pos.mpr hk) (hn.trans_le hh)]

end RotationSimplex
