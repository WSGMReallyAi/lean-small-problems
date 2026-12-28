module

public import Mathlib

/-!
# 一条二次型行与同一对中心的两个整数

三个坐标中保留实际读数 N。两个相邻子式为零时，可以不用给中心约分。
-/

@[expose] public section
namespace Erdos677.PrimalAxis
variable {R : Type*} [CommRing R]

def left (C d n a c N : R) := d * (C * (a + c) - 3 * N) - n * C * (a - c)
def mid (C d b : R) := -d * C * b
def right (C d n a c N : R) := d * (C * (a + c) - 3 * N) + n * C * (a - c)

def first (C d n a b c N x y : R) :=
  left C d n a c N * y - mid C d b * x
def second (C d n a b c N x y : R) :=
  mid C d b * y - right C d n a c N * x

variable {C d n a b c N x y u v w : R}

theorem product (hN : N = a * x ^ 2 + b * x * y + c * y ^ 2)
    (hl : u * y = v * x) (hr : v * y = w * x) :
    N * v = x * y * (a * u + b * v + c * w) := by
  rw [hN]
  linear_combination -a * x * hl + c * y * hr

theorem compatible (hN : N = a * x ^ 2 + b * x * y + c * y ^ 2)
    (hl : first C d n a b c N x y = 0) (hr : second C d n a b c N x y = 0) :
    2 * d * n * x * y * N * (2 * C - 3 * (x ^ 2 + y ^ 2)) =
      (n - d) * mid C d b * (x ^ 2 - y ^ 2) ^ 2 := by
  unfold first second left right mid at *
  linear_combination
    4 * C * d * n * x * y * hN +
    x * (n * (x ^ 2 + y ^ 2) - d * (x ^ 2 - y ^ 2)) * hl -
    y * (n * (x ^ 2 + y ^ 2) + d * (x ^ 2 - y ^ 2)) * hr

theorem triple_zero [IsDomain R] (hC : C ≠ 0) (hd : d ≠ 0) (hn : n ≠ 0)
    (h₂ : (2 : R) ≠ 0) (hN : N = 0) (hu : left C d n a c N = 0)
    (hv : mid C d b = 0) (hw : right C d n a c N = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  subst N
  unfold left at hu
  unfold right at hw
  unfold mid at hv
  have h₁ : 2 * d * C * (a + c) = 0 := by linear_combination hu + hw
  have h₃ : 2 * n * C * (a - c) = 0 := by linear_combination hw - hu
  have h₄ := (mul_eq_zero.mp h₁).resolve_left (by exact mul_ne_zero (mul_ne_zero h₂ hd) hC)
  have h₅ := sub_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_left
    (mul_ne_zero (mul_ne_zero h₂ hn) hC))
  have h₆ : 2 * a = 0 := by rw [← h₅] at h₄; rwa [two_mul]
  have ha := (mul_eq_zero.mp h₆).resolve_left h₂
  exact ⟨ha, (mul_eq_zero.mp hv).resolve_left (mul_ne_zero (neg_ne_zero.mpr hd) hC),
    h₅.symm.trans ha⟩

theorem nonzero [IsDomain R] (hC : C ≠ 0) (hd : d ≠ 0) (hn : n ≠ 0) (hg : n - d ≠ 0)
    (h₂ : (2 : R) ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hdif : x ^ 2 - y ^ 2 ≠ 0)
    (hs : 2 * C - 3 * (x ^ 2 + y ^ 2) ≠ 0)
    (hrow : ¬(a = 0 ∧ b = 0 ∧ c = 0))
    (hN : N = a * x ^ 2 + b * x * y + c * y ^ 2)
    (hl : first C d n a b c N x y = 0) (hr : second C d n a b c N x y = 0) :
    N * mid C d b ≠ 0 := by
  have h := compatible hN hl hr
  have iff₀ : N = 0 ↔ mid C d b = 0 := by
    simpa only [mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0), h₂,hd,hn,hx,hy,hs,hg,hdif,
      false_or, or_false] using congrArg (· = 0) h |>.to_iff
  intro he
  have hv := (mul_eq_zero.mp he).elim iff₀.mp id
  have hu := sub_eq_zero.mp hl
  have hw := sub_eq_zero.mp hr
  rw [hv, zero_mul] at hu hw
  exact hrow (triple_zero hC hd hn h₂ (iff₀.mpr hv)
    ((mul_eq_zero.mp hu).resolve_right hy) hv ((mul_eq_zero.mp hw.symm).resolve_right hx))

theorem lower {C d n a b c N x y : ℤ}
    (hC : C ≠ 0) (hd : d ≠ 0) (hn : n ≠ 0) (hg : n - d ≠ 0)
    (hx : 0 < x) (hy : 0 < y) (hdif : x ^ 2 - y ^ 2 ≠ 0)
    (hs : 2 * C - 3 * (x ^ 2 + y ^ 2) ≠ 0)
    (hrow : ¬(a = 0 ∧ b = 0 ∧ c = 0))
    (hN : N = a * x ^ 2 + b * x * y + c * y ^ 2)
    (hl : first C d n a b c N x y = 0) (hr : second C d n a b c N x y = 0) :
    x * y ≤ |N * mid C d b| := by
  have hne := nonzero hC hd hn hg (by norm_num) hx.ne' hy.ne' hdif hs hrow hN hl hr
  have hdv : x * y ∣ N * mid C d b := ⟨_, product hN (sub_eq_zero.mp hl) (sub_eq_zero.mp hr)⟩
  exact Int.le_of_dvd (abs_pos.mpr hne) (by
    rcases abs_choice (N * mid C d b) with h|h
    · rwa [h]
    · rw [h]; exact dvd_neg.mpr hdv)

end Erdos677.PrimalAxis
