module

public import LeanSmallProblems.Erdos677.PrimalDivisor

/-!
# 两个子式的共同核与二次式

在共同核上，Q 乘一个平方后恰为中心乘积、读数和中项的乘积。
这也排除了只用整除下界时可能漏掉的零值。
-/

@[expose] public section
namespace Erdos677.PrimalKernel
open PrimalAxis PrimalBend PrimalDivisor

variable {R : Type*} [CommRing R] {C d n a b c N x y : R}

theorem two_axes (hl : first C d n a b c N x y = 0)
    (hr : second C d n a b c N x y = 0) :
    2 * d * x * y * (C * (a + c) - 3 * N) = (x ^ 2 + y ^ 2) * mid C d b ∧
    2 * x * y * (n * C * (a - c)) = -(x ^ 2 - y ^ 2) * mid C d b := by
  unfold first second left right at *
  constructor
  · linear_combination x * hl - y * hr
  · linear_combination -x * hl - y * hr

theorem evaluate (hN : N = a * x ^ 2 + b * x * y + c * y ^ 2)
    (hl : first C d n a b c N x y = 0) (hr : second C d n a b c N x y = 0) :
    (2 * d * x * y) ^ 2 * quad C d n a b c N =
      8 * C * d ^ 2 * n * x * y * mid C d b * N := by
  obtain ⟨hs, hw⟩ := two_axes hl hr
  have hc := compatible hN hl hr
  unfold mid at *
  unfold quad
  linear_combination
    (d * (2 * n - d) * (2 * d * x * y * (C * (a + c) - 3 * N) +
      (x ^ 2 + y ^ 2) * (-d * C * b)) + 12 * d ^ 2 * n * x * y * N) * hs -
    d ^ 2 * (2 * x * y * (n * C * (a - c)) - (x ^ 2 - y ^ 2) * (-d * C * b)) * hw -
    2 * d * (-d * C * b) * hc

theorem off_cone [IsDomain R] (hC : C ≠ 0) (hd : d ≠ 0) (hn : n ≠ 0)
    (hg : n - d ≠ 0) (h₂ : (2 : R) ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hdif : x ^ 2 - y ^ 2 ≠ 0) (hs : 2 * C - 3 * (x ^ 2 + y ^ 2) ≠ 0)
    (hrow : ¬(a = 0 ∧ b = 0 ∧ c = 0))
    (hN : N = a * x ^ 2 + b * x * y + c * y ^ 2)
    (hl : first C d n a b c N x y = 0) (hr : second C d n a b c N x y = 0) :
    quad C d n a b c N ≠ 0 := by
  have hp := nonzero hC hd hn hg h₂ hx hy hdif hs hrow hN hl hr
  have h₈ : (8 : R) ≠ 0 := by
    rw [show (8 : R) = 2 ^ 3 by ring]
    exact pow_ne_zero 3 h₂
  have he := evaluate hN hl hr
  intro hq
  rw [hq, mul_zero, mul_assoc _ (mid C d b), mul_comm (mid C d b) N] at he
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero h₈ hC) (pow_ne_zero 2 hd)) hn) hx) hy) hp) he.symm

theorem bound {C d n a b c N x y : ℤ}
    (hC : C ≠ 0) (hd : d ≠ 0) (hn : n ≠ 0) (hg : n - d ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hdif : x ^ 2 - y ^ 2 ≠ 0)
    (hs : 2 * C - 3 * (x ^ 2 + y ^ 2) ≠ 0)
    (hrow : ¬(a = 0 ∧ b = 0 ∧ c = 0))
    (hN : N = a * x ^ 2 + b * x * y + c * y ^ 2) :
    1 ≤ |quad C d n a b c N| ∨ C ≤ |first C d n a b c N x y| ∨
    C ≤ |second C d n a b c N x y| := by
  by_contra! hr
  obtain ⟨h₁,h₂,h₃⟩ := hr
  have hq := small (one_dvd _) h₁
  obtain ⟨hL,hR⟩ := pair_dvd hq x y
  exact off_cone hC hd hn hg (by norm_num) hx hy hdif hs hrow hN (small hL h₂)
    (small hR h₃) hq

end Erdos677.PrimalKernel
