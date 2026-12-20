module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # The five-summand comparison and normalization identities -/
@[expose] public section
namespace RotationPenta

/-- Moving a nonnegative amount between bins toward balance can only help. -/
theorem compare {x y : ℝ} (h₁ : x ≤ y) (h₂ : -x ≤ y) : |x| ≤ |y| := by
  exact le_trans (abs_le.mpr ⟨by linarith, h₁⟩) (le_abs_self _)

/-- The split "largest against the rest" minimizes among singletons. -/
theorem singleton {s a d : ℝ} (ha : a ≤ d) (hs : a + d ≤ s) :
    |2 * d - s| ≤ |2 * a - s| := by
  rw [← abs_neg (2 * a - s)]
  exact compare (by linarith) (by linarith)

/-- Among two pairs, match the extremes. -/
theorem pairs {a b c d : ℝ} (h₁ : a ≤ b) (h₂ : b ≤ c) (h₃ : c ≤ d) :
    |a + d - b - c| ≤ |b + d - a - c| ∧
    |a + d - b - c| ≤ |c + d - a - b| := by
  constructor <;> exact compare (by linarith) (by linarith)

theorem empty_split {s a : ℝ} (ha : 0 ≤ a) (hs : a ≤ s) :
    |2 * a - s| ≤ |s| := compare (by linarith) (by linarith)

/-- Principal complex square root not required. -/
theorem real_part {x y a b : ℝ} (ha : a = x ^ 2 - y ^ 2) (hb : b = 2 * x * y) :
    a ^ 2 + b ^ 2 = (x ^ 2 + y ^ 2) ^ 2 ∧
    2 * ((x ^ 2 + y ^ 2) + a) = (2 * x) ^ 2 := by
  rw [ha, hb]
  constructor <;> ring

theorem separation {x bound : ℝ} (h : x ≠ 0 → bound ≤ x ^ 2)
    (hx : |x| ^ 2 < bound) : x = 0 := by
  rw [sq_abs] at hx
  by_contra hn
  exact hx.not_ge (h hn)

/-- Normalizing the unique relation between the five linear forms. -/
theorem normalize {p c x : ℝ} (h : c * p ^ 2 = 1) :
    c * (p * x) ^ 3 = p * x ^ 3 := by
  calc
    _ = c * p ^ 2 * (p * x ^ 3) := by ring
    _ = _ := by rw [h, one_mul]

/-- The Jacobian fills the four missing square-free monomials. -/
theorem jacobian {a b c d : ℝ} (h₁ : b + c + d = 0) (h₂ : a + c + d = 0)
    (h₃ : a + b + d = 0) (h₄ : a + b + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end RotationPenta
