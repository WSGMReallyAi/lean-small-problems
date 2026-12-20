module
public import LeanSmallProblems.BlackHoles.RotationDecision

/-! # A family in arbitrarily many variables with a common radial parameter -/
@[expose] public section
namespace RotationHinge

def term (x r : ℝ) : ℝ := x ^ 3 - 3 * x * r ^ 2

theorem clamp (x r : ℝ) (hr : 0 ≤ r) :
    term x r ≤ term (max x (-r)) r := by
  rcases le_total (-r) x with h | h
  · rw [max_eq_left h]
  rw [max_eq_right h]
  unfold term
  nlinarith only [mul_nonpos_of_nonpos_of_nonneg (show x - 2 * r ≤ 0 by linarith)
    (sq_nonneg (x + r))]

theorem floor_value (x r : ℝ) (hr : 0 ≤ r) (hx : -r ≤ x) :
    -(2 * r ^ 3) ≤ term x r := by
  unfold term
  nlinarith only [mul_nonneg (show 0 ≤ x + 2 * r by linarith) (sq_nonneg (x - r))]

theorem descent {x y r : ℝ} (h : -r ≤ x) (h' : x ≤ y) (h'' : y ≤ r) :
    term y r ≤ term x r := by
  have hx : x ^ 2 ≤ r ^ 2 := by nlinarith
  have hy : y ^ 2 ≤ r ^ 2 := by nlinarith
  unfold term
  nlinarith only [mul_nonneg (sub_nonneg.mpr h')
    (show 0 ≤ 3 * r ^ 2 - (y ^ 2 + x * y + x ^ 2) by nlinarith [sq_nonneg (x - y)])]

theorem pivot {c s a : ℝ} (ha : 0 < a) :
    (∃ u : ℝ, u ^ 2 < 1 ∧ s + a * u = c) ↔ |c - s| < a := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [abs_lt]
    constructor
    · nlinarith [mul_pos ha (show 0 < 1 + u by nlinarith)]
    nlinarith [mul_pos ha (show 0 < 1 - u by nlinarith)]
  intro h
  refine ⟨(c - s) / a, ?_, by rw [mul_div_cancel₀ _ ha.ne']; ring⟩
  rw [div_pow, div_lt_iff₀ (sq_pos_of_pos ha), one_mul]
  rw [abs_lt] at h
  nlinarith [mul_pos (sub_pos.mpr h.2) (sub_pos.mpr h.1)]

theorem endpoint {c s a : ℝ} (ha : 0 < a) :
    |c - s| = a ↔ s + a = c ∨ s - a = c := by
  rw [abs_eq ha.le]
  constructor <;> rintro (h|h) <;> [left; right; left; right] <;> linarith

theorem critical {x r : ℝ} (hr : 0 < r) (h : x ^ 2 = r ^ 2) :
    x / r = 1 ∨ x / r = -1 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · left; exact (div_eq_iff hr.ne').mpr (by linarith)
  right; exact (div_eq_iff hr.ne').mpr (by linarith)

theorem gap {a x r : ℝ} (ha : 0 < a) (h : 3 * a * (x ^ 2 - r ^ 2) < 0) :
    (x / r) ^ 2 < 1 := by
  have hx : x ^ 2 < r ^ 2 := by
    by_contra! he
    exact h.not_ge (mul_nonneg (by positivity) (sub_nonneg.mpr he))
  rw [div_pow, div_lt_iff₀ ((sq_nonneg x).trans_lt hx), one_mul]
  exact hx

theorem shift {s w a b c : ℝ} (h : a ≤ b) (hc : c < w - 2 * (s + b)) :
    c < w - 2 * (s + a) := by linarith

end RotationHinge
