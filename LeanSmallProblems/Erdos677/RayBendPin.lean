module

public import LeanSmallProblems.Erdos677.RayMixedBand

/-!
# 一次与二次整多项式的联合分离
-/

@[expose] public section
namespace Erdos677.Ray

theorem pin_integer {z : ℤ} (h : |(z : ℝ)| < 1) : z = 0 := by
  have e : |z| < 1 := by exact_mod_cast h
  obtain ⟨_,_⟩ := abs_lt.mp e
  omega

theorem pin_linear {x y l j : ℤ} {r : ℝ} (hy : y ≠ 0) (hr : r * y = (x : ℝ))
    (h : |(l : ℝ) * x + j * y| < 1) : (l : ℝ) * r + j = 0 := by
  have h0 : l * x + j * y = 0 := pin_integer (by push_cast; exact h)
  have e : (l : ℝ) * x + j * y = 0 := by exact_mod_cast h0
  apply (mul_eq_zero.mp (show ((l : ℝ) * r + j) * y = 0 from ?_)).resolve_right
    (by exact_mod_cast hy)
  linear_combination l * hr + e

theorem pin_quadratic {a b c l j : ℤ} {r : ℝ} (hl : l ≠ 0)
    (he : (l : ℝ) * r + j = 0)
    (h : |(l : ℝ) ^ 2 * (a * r ^ 2 + b * r + c)| < 1) :
    (a : ℝ) * r ^ 2 + b * r + c = 0 := by
  have h0 : (l : ℝ) ^ 2 * (a * r ^ 2 + b * r + c) =
      ((a * j ^ 2 - b * j * l + c * l ^ 2 : ℤ) : ℝ) := by
    push_cast
    linear_combination (a * (l * r - j) + b * l) * he
  rw [h0] at h
  rw [pin_integer h, Int.cast_zero] at h0
  exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 (by exact_mod_cast hl))

/-- 重根时用首项系数，单根时用导数平方的整数性。 -/
theorem pin_separation {a b c : ℤ} {r ξ : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hr : (a : ℝ) * r ^ 2 + b * r + c = 0)
    (hp : 0 < ξ - r) (hsmall : (|(a : ℝ)| + 1) * (ξ - r) < 1) :
    (ξ - r) ^ 2 ≤ |(a : ℝ) * ξ ^ 2 + b * ξ + c| := by
  have ht : (a : ℝ) * ξ ^ 2 + b * ξ + c =
      (ξ - r) * ((2 * a * r + b) + a * (ξ - r)) := by
    linear_combination hr
  rw [ht, abs_mul, abs_of_pos hp, sq]
  apply mul_le_mul_of_nonneg_left _ hp.le
  by_cases hd : 2 * (a : ℝ) * r + b = 0
  · have ha : 1 ≤ |a| := by
      have hn : a ≠ 0 := by
        intro h
        rw [h] at hd
        simp only [Int.cast_zero, mul_zero, zero_mul, zero_add, Int.cast_eq_zero] at hd
        exact hab.elim (· h) (· hd)
      have := abs_pos.mpr hn
      omega
    have h' : 1 ≤ |(a : ℝ)| := by exact_mod_cast ha
    rw [hd, zero_add, abs_mul, abs_of_pos hp]
    exact le_mul_of_one_le_left hp.le h'
  have hs : 1 ≤ |2 * (a : ℝ) * r + b| := by
    have e : (2 * (a : ℝ) * r + b) ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℝ) := by
      push_cast
      linear_combination (4 * a) * hr
    have hpos := sq_pos_of_ne_zero hd
    rw [e] at hpos
    have hz : 0 < b ^ 2 - 4 * a * c := by exact_mod_cast hpos
    have ho : (1 : ℝ) ≤ ((b ^ 2 - 4 * a * c : ℤ) : ℝ) := by
      exact_mod_cast (show 1 ≤ b ^ 2 - 4 * a * c by omega)
    rw [← e, ← sq_abs] at ho
    nlinarith only [ho,abs_nonneg (2 * (a : ℝ) * r + b)]
  have hh := abs_sub_abs_le_abs_sub (2 * (a : ℝ) * r + b) (-(a * (ξ - r)))
  rw [abs_neg, abs_mul, abs_of_pos hp, sub_neg_eq_add] at hh
  linarith only [hh,hs,hsmall]

/-- 一次关系把大高度点的二次式压到有界分母，再用根的分离。 -/
theorem pin_exclusion {a b c x y l j : ℤ} {r ξ : ℝ}
    (hy : y ≠ 0) (hr : r * y = (x : ℝ)) (hab : a ≠ 0 ∨ b ≠ 0)
    (hne : l ≠ 0 ∨ j ≠ 0)
    (h₁ : |(l : ℝ) * x + j * y| < 1)
    (h₂ : |(l : ℝ) ^ 2 * (a * r ^ 2 + b * r + c)| < 1)
    (hp : 0 < ξ - r) (hsmall : (|(a : ℝ)| + 1) * (ξ - r) < 1)
    (ht : |(a : ℝ) * ξ ^ 2 + b * ξ + c| < (ξ - r) ^ 2) : False := by
  have e := pin_linear hy hr h₁
  have hl : l ≠ 0 := by
    intro h
    rw [h] at e
    simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at e
    exact hne.elim (· h) (· e)
  exact ht.not_ge (pin_separation hab (pin_quadratic hl e h₂) hp hsmall)

end Erdos677.Ray
