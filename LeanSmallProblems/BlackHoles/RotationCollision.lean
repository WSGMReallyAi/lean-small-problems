module
public import LeanSmallProblems.BlackHoles.RotationDecision
public import Mathlib.Tactic.FieldSimp

/-! # Signed angular equation and variation of a constrained cubic -/
@[expose] public section
namespace RotationCollision

theorem exclude_same {t q r c b a d : ℝ}
    (hq : |t| ≤ q) (hr : 1 ≤ r) (hp : 0 < b) (ha : 999 / 1000 ≤ a)
    (ht : |t| ≤ r) (hc : |c - b| ≤ 1 / 1000) (hd : |d| ≤ 81 / 100 * r) :
    0 < c * t + b * q + a * r + d := by
  have h := (abs_mul (c - b) t).le.trans
    (mul_le_mul hc ht (abs_nonneg _) (by norm_num))
  nlinarith [(abs_le.mp h).1, (abs_le.mp hd).1, (abs_le.mp hq).1,
    mul_nonneg (show 0 ≤ a - 999 / 1000 by linarith) (show 0 ≤ r by linarith)]

theorem root_bound {t q r c b a d : ℝ}
    (hq : |t| ≤ q) (hr : 1 ≤ r) (hc : c ≤ 1001 / 1000) (hp : 0 ≤ c)
    (hb : b ≤ 1001 / 1000) (ha : 999 / 1000 ≤ a)
    (hd : |d| ≤ 81 / 100) (hf : c * t + b * q - a * r + d = 0) :
    9 / 100 < q := by
  nlinarith [(abs_le.mp hq).2, (abs_le.mp hd).2, (abs_nonneg t),
    mul_le_mul_of_nonneg_left (abs_le.mp hq).2 hp,
    mul_nonneg (show 0 ≤ 1001 / 1000 - c by linarith) (show 0 ≤ q by linarith [abs_nonneg t]),
    mul_nonneg (show 0 ≤ 1001 / 1000 - b by linarith) (show 0 ≤ q by linarith [abs_nonneg t]),
    mul_le_mul_of_nonneg_left hr (show 0 ≤ a by linarith)]

theorem slope {t q r c b a : ℝ} (hq : 0 < q) (hr : q ≤ r) (ht : -q ≤ t)
    (ha : 0 < a) (hb : a ≤ b) (hc : b ≤ c) :
    a * q / r ≤ c + t * (b / q - a / r) := by
  have hr' := hq.trans_le hr
  have h : 0 ≤ b / q - a / r := sub_nonneg.mpr (div_le_div₀ (by linarith) hb hq hr)
  calc
    _ ≤ c + (-q) * (b / q - a / r) := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hc hr'.le]
    _ ≤ _ := by gcongr

theorem secant {x y q p r s : ℝ} (hq : 0 < q + p) (hr : 0 < r + s)
    (hq' : q ^ 2 - p ^ 2 = x ^ 2 - y ^ 2) (hr' : r ^ 2 - s ^ 2 = x ^ 2 - y ^ 2) (a b c : ℝ) :
    c * x + b * q - a * r - (c * y + b * p - a * s) =
      (x - y) * (c + (x + y) * (b / (q + p) - a / (r + s))) := by
  have h : (x - y) * (x + y) / (q + p) = q - p := (div_eq_iff hq.ne').mpr (by linarith)
  have k : (x - y) * (x + y) / (r + s) = r - s := (div_eq_iff hr.ne').mpr (by linarith)
  linear_combination a * k - b * h

theorem unique {x y q r a b c d e : ℝ}
    (ha : 999 / 1000 ≤ a) (hb : a ≤ b) (hc : b ≤ c)
    (hq : 18 / 100 ≤ q) (hr : q ≤ r) (hu : r ≤ 4) (ht : -q ≤ x + y)
    (hd : |d - e| ≤ 1 / 1000 * |x - y|)
    (hf : (x - y) * (c + (x + y) * (b / q - a / r)) + (d - e) = 0) : x = y := by
  have h := slope (by linarith : 0 < q) hr ht (by linarith : 0 < a) hb hc
  have k : 1 / 100 < a * q / r := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  have hp := k.trans_le h
  have hz := congrArg abs (show (x - y) * (c + (x + y) * (b / q - a / r)) = -(d - e) by linarith)
  rw [abs_mul, abs_of_pos (show 0 < c + (x + y) * (b / q - a / r) by linarith), abs_neg] at hz
  by_contra hn
  nlinarith [abs_pos.mpr (sub_ne_zero.mpr hn)]

theorem reciprocal {v q r : ℝ} (hv : 0 < v) (hq : v ≤ q) (hr : q ≤ r) :
    1 / r ≤ 1 / v - 1 / q + 1 / r ∧ 1 / r ≤ 1 / v + 1 / q - 1 / r := by
  have h := one_div_le_one_div_of_le hv hq
  have k := one_div_le_one_div_of_le (hv.trans_le hq) hr
  constructor <;> linarith

variable {ι : Type*} [Fintype ι]

/-- Derivative with respect to moving weights and moving second constraint.
The section coordinate stays fixed. -/
theorem envelope (w y H dw dy dH : ι → ℝ) (i : ι) (A B : ℝ)
    (hs : ∀ j, j ≠ i → y j ^ 2 = A + B * H j) (hi : dy i = 0)
    (h₁ : ∑ j, (dw j * y j + w j * dy j) = 0)
    (h₂ : ∑ j, (dw j * H j * y j + w j * dH j * y j + w j * H j * dy j) = 0) :
    ∑ j, (dw j * y j ^ 3 / 3 + w j * y j ^ 2 * dy j) =
      ∑ j, (dw j * (y j ^ 3 / 3 - (A + B * H j) * y j) - B * w j * dH j * y j) := by
  conv_lhs => rw [← sub_zero (∑ j, _), ← mul_zero A, ← h₁]
  conv_lhs => rw [← sub_zero (_ - _), ← mul_zero B, ← h₂]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i
  · subst j
    rw [hi]
    ring
  rw [hs j h]
  ring

theorem decreasing {z d : ℝ} (hz : 74 / 100 ≤ z) (hd : 40 / 100 ≤ d) :
    (1 - 3 * z ^ 2 - 2 * d) / 3 < -(2 / 5) := by nlinarith

theorem separation {l p q h b : ℝ} (hl : 0 < l) (hp : l * h ≤ p - b)
    (hq : l * h ≤ b - q) (hh : 0 < h) : q < p ∧ 2 * l * h ≤ p - q := by
  constructor <;> nlinarith

end RotationCollision
