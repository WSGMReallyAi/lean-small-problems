module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

/-! # Real and conjugate summands on a hyperplane -/
@[expose] public section
namespace RotationCircuit

theorem mixed {x y t : ℝ} (hx : x ^ 2 = t - 1) (hy : -(y ^ 2) = t) : False := by
  nlinarith [sq_nonneg x, sq_nonneg y]

/-- A real nonzero square forces a common nonnegative multiplier. -/
theorem real_square {x y t : ℝ} (ht : 0 < t) (hx : x ^ 2 - y ^ 2 = t)
    (hy : 2 * x * y = 0) : y = 0 := by
  rcases mul_eq_zero.mp hy with h | h
  · have : x = 0 := by linarith
    nlinarith [sq_nonneg y]
  exact h

/-- Along the missing ray the imaginary part of each chosen root is negative. -/
theorem complex_square {x y : ℝ} (hy : 2 * x * y = -1) :
    0 < x ∧ y < 0 ∨ x < 0 ∧ 0 < y := by
  have h : x * y < 0 := by linarith
  exact mul_neg_iff.mp h

theorem same_root {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hp : a * b = c * d) (hs : a ^ 2 - b ^ 2 = c ^ 2 - d ^ 2) :
    a = c ∧ b = d := by
  have h : (a - c) * (a + c) = (b - d) * (b + d) := by linarith
  rcases lt_trichotomy a c with h' | h' | h'
  · have hd' : d < b := by
      by_contra! hn
      exact (mul_lt_mul_of_pos_right h' hb).not_ge
        ((mul_le_mul_of_nonneg_left hn hc.le).trans hp.ge)
    exact False.elim ((mul_neg_of_neg_of_pos (sub_neg.mpr h') (add_pos ha hc)).not_ge
      (h.symm ▸ (mul_pos (sub_pos.mpr hd') (add_pos hb hd)).le :
        0 ≤ (a - c) * (a + c)))
  · subst c
    exact ⟨rfl, mul_left_cancel₀ ha.ne' hp⟩
  have hd' : b < d := by
    by_contra! hn
    exact (mul_lt_mul_of_pos_right h' hd).not_ge
      ((mul_le_mul_of_nonneg_left hn ha.le).trans hp.le)
  have hn := mul_neg_of_neg_of_pos (sub_neg.mpr hd') (add_pos hb hd)
  linarith only [hn, h, mul_pos (sub_pos.mpr h') (add_pos ha hc)]

theorem shared_sign {x y a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 0 < x * y) : a * x + b * y ≠ 0 := by
  rcases mul_pos_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact (add_pos (mul_pos ha hx) (mul_pos hb hy)).ne'
  exact (add_neg (mul_neg_of_pos_of_neg ha hx) (mul_neg_of_pos_of_neg hb hy)).ne

theorem imbalance {A p t c : ℝ} (hp : 0 < p) (hc : 0 < c)
    (ht : t ^ 2 + 1 = c ^ 2) (hs : p ≤ |A|) : p * t + A * c ≠ 0 := by
  intro h
  have he : |A| * c = p * |t| := by
    rw [← abs_of_pos hc, ← abs_mul, ← neg_eq_of_add_eq_zero_right h, abs_neg, abs_mul,
        abs_of_pos hp]
  have htc : |t| < c := by nlinarith [sq_abs t, abs_nonneg t]
  linarith [mul_lt_mul_of_pos_left htc hp,
    mul_le_mul_of_nonneg_right hs hc.le]

theorem nodal_disk (a x : ℝ) :
    a * x ^ 3 - 3 * a * x * (1 + x) ^ 2 =
      -3 * a * x - 6 * a * x ^ 2 - 2 * a * x ^ 3 := by ring

end RotationCircuit
