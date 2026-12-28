module

public import LeanSmallProblems.Erdos677.PrimalBend

/-!
# 二次式为零时的公共整除和整数下界
-/

@[expose] public section
namespace Erdos677.PrimalDivisor
open PrimalAxis PrimalBend
variable {C d n a b c N x y : ℤ}

theorem content (h : quad C d n a b c N = 0) : C ∣ 3 * d * N := by
  have hh : C ^ 2 ∣ ((n - d) * C * (a + c) + 3 * d * N) ^ 2 :=
    ⟨_, (sub_eq_zero.mp h).symm⟩
  have hl := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hh
  exact (dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_left C (n - d)) (a + c))).mp hl

theorem read_dvd (hd : d = 3 * C - 24) (h : quad C d n a b c N = 0) :
    C ∣ 72 * N := by
  have hh := content h
  rw [hd, show 3 * (3 * C - 24) * N = C * (9 * N) - 72 * N by ring] at hh
  exact (dvd_sub_right (dvd_mul_right C (9 * N))).mp hh

theorem pair_dvd (h : quad C d n a b c N = 0) (x y : ℤ) :
    C ∣ first C d n a b c N x y ∧ C ∣ second C d n a b c N x y := by
  have hv : C ∣ mid C d b := dvd_mul_of_dvd_left (dvd_mul_left C (-d)) _
  have hw : C ∣ n * C * (a - c) := dvd_mul_of_dvd_left (dvd_mul_left C n) _
  have hu : C ∣ d * (C * (a + c) - 3 * N) := by
    rw [mul_sub, show d * (3 * N) = 3 * d * N by ring]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (content h)
  exact ⟨dvd_sub (dvd_mul_of_dvd_left (dvd_sub hu hw) _) (dvd_mul_of_dvd_left hv _),
    dvd_sub (dvd_mul_of_dvd_left hv _) (dvd_mul_of_dvd_left (dvd_add hu hw) _)⟩

theorem small {w : ℤ} (hw : C ∣ w) (hs : |w| < C) : w = 0 := by
  by_contra hn
  exact hs.not_ge (Int.le_of_dvd (abs_pos.mpr hn) (by
    rcases abs_choice w with h|h
    · rwa [h]
    · rw [h]; exact dvd_neg.mpr hw))

theorem obstruction
    (hC : C ≠ 0) (hd : d ≠ 0) (hn : n ≠ 0) (hg : n - d ≠ 0)
    (hx : 0 < x) (hy : 0 < y) (hdif : x ^ 2 - y ^ 2 ≠ 0)
    (hs : 2 * C - 3 * (x ^ 2 + y ^ 2) ≠ 0)
    (hrow : ¬(a = 0 ∧ b = 0 ∧ c = 0))
    (hN : N = a * x ^ 2 + b * x * y + c * y ^ 2) :
    1 ≤ |quad C d n a b c N| ∨ C ≤ |first C d n a b c N x y| ∨
    C ≤ |second C d n a b c N x y| ∨ x * y ≤ |N * mid C d b| := by
  by_contra! hr
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hr
  obtain ⟨hL,hR⟩ := pair_dvd (small (one_dvd _) h₁) x y
  exact h₄.not_ge (lower hC hd hn hg hx hy hdif hs hrow hN (small hL h₂) (small hR h₃))

end Erdos677.PrimalDivisor
