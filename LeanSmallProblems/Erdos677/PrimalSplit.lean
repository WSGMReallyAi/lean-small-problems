module

public import LeanSmallProblems.Erdos677.PrimalPell

/-! # 互反式降到二次时的判别式与平方分支的高度 -/

@[expose] public section
namespace Erdos677.PrimalSplit
open PrimalPell

theorem discriminant {R : Type*} [CommRing R] (C r D E : R) :
    PrimalPell.slope C r D E = (6 * D * E) ^ 2 + 8 * C * r * scale C r D E := by
  unfold PrimalPell.slope scale
  ring

theorem positive {C r d D E H j : ℤ}
    (hd : 0 < d) (hr : r ≠ 0) (hL : scale C r D E ≠ 0)
    (hp : 5 * H ^ 2 + 4 * d * r ^ 2 * scale C r D E = 5 * PrimalPell.slope C r D E * j ^ 2) :
    0 < PrimalPell.slope C r D E := by
  rcases lt_or_gt_of_ne hL with hl|hl
  · have h₁ : 4 * C * r + 6 * D ^ 2 < 0 := by
      unfold scale at hl
      nlinarith [sq_nonneg E]
    have h₂ : 4 * C * r + 6 * E ^ 2 < 0 := by
      unfold scale at hl
      nlinarith [sq_nonneg D]
    exact mul_pos_of_neg_of_neg h₁ h₂
  · by_contra! hs
    have h₁ : 0 < 4 * d * r ^ 2 * scale C r D E := by positivity
    have h₂ := mul_nonpos_of_nonpos_of_nonneg (show 5 * PrimalPell.slope C r D E ≤ 0 by linarith)
      (sq_nonneg j)
    linarith [sq_nonneg H]

theorem split {H d r L j v : ℤ} (hd : 0 < d) (hr : r ≠ 0) (hL : L ≠ 0)
    (hp : 5 * H ^ 2 + 4 * d * r ^ 2 * L = 5 * v ^ 2 * j ^ 2) :
    5 * |v * j| ≤ 4 * d * r ^ 2 * |L| := by
  have h : 4 * d * r ^ 2 * L = 5 * ((v * j - H) * (v * j + H)) := by
    linear_combination hp
  have hn : (v * j - H) * (v * j + H) ≠ 0 :=
    right_ne_zero_of_mul (show 5 * ((v * j - H) * (v * j + H)) ≠ 0 by
      rw [← h]; exact mul_ne_zero (by positivity) hL)
  have hm := Int.one_le_abs (left_ne_zero_of_mul hn)
  have hk := Int.one_le_abs (right_ne_zero_of_mul hn)
  have hx : |v * j| ≤ |v * j - H| * |v * j + H| := by
    have ht := abs_add_le (v * j - H) (v * j + H)
    rw [show v * j - H + (v * j + H) = 2 * (v * j) by ring,abs_mul,
      abs_of_pos (show (0:ℤ) < 2 by decide)] at ht
    linarith [le_mul_of_one_le_left (abs_nonneg (v * j + H)) hm,
      le_mul_of_one_le_right (abs_nonneg (v * j - H)) hk]
  have ht := congrArg abs h
  rw [abs_mul (4 * d * r ^ 2),abs_of_pos (show 0 < 4 * d * r ^ 2 by positivity),
    abs_mul 5,abs_of_pos (show (0:ℤ) < 5 by decide),abs_mul (v * j - H)] at ht
  linarith only [ht,hx]

theorem fifth {K d r j L Z T : ℝ}
    (hd : d ≤ 3 * K) (hr : 0 < r) (hz : 0 ≤ Z)
    (hL : 0 ≤ L) (h₁ : T * r ≤ 3 * j * Z) (h₂ : 5 * j ≤ 4 * d * r ^ 2 * L)
    (h₃ : K * r ≤ Z ^ 2 / 4) (h₄ : L ≤ 7 * Z ^ 2) :
    T ≤ 13 * Z ^ 5 := by
  apply le_of_mul_le_mul_right _ hr
  have hh : d * r ≤ 3 * (Z ^ 2 / 4) := by nlinarith
  have he := mul_le_mul_of_nonneg_right hh (show 0 ≤ r * L by positivity)
  have hf := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ Z ^ 2 * r by positivity)
  have hg : 5 * j ≤ 21 * Z ^ 4 * r := by linarith only [h₂,he,hf]
  linarith only [h₁,mul_le_mul_of_nonneg_right hg hz,show 0 ≤ Z ^ 5 * r by positivity]

end Erdos677.PrimalSplit
