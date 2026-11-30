module

public import Mathlib

/-!
# 环境自检

几个用到 Mathlib 的小定理，用来确认 Lean 4 + Mathlib 环境可用。
-/

public section

/-- 平方和非负：用到 Mathlib 的 `positivity`。 -/
theorem sq_add_sq_nonneg (a b : ℝ) : 0 ≤ a ^ 2 + b ^ 2 := by
  positivity

/-- 均值不等式的一个简单形式：`2ab ≤ a² + b²`。 -/
theorem two_mul_le_sq_add_sq' (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- 存在无穷多个素数（直接引用 Mathlib 的 `Nat.exists_infinite_primes`）。 -/
theorem exists_prime_ge (n : ℕ) : ∃ p, n ≤ p ∧ p.Prime :=
  Nat.exists_infinite_primes n
