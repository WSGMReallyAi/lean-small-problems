module

public import Mathlib

/-!
# 间距与系数比之间的整数障碍

设 K = k² - 1，X 为中心，a / b = d (B - A) / (k (B + A))。
把递推的前三个余项乘 a / (B - A)，得到整数 w、y、z。
先用第一项锁定 3 b w，再用下一项排除唯一余下的等号。
-/

@[expose] public section
namespace Erdos677.ShiftGap

variable {K d X a b w y z : ℤ}

theorem size (ha : 1 ≤ a) (hb : 1 ≤ b) (hK : 8 ≤ K)
    (hd : 2 * a ^ 2 * (K + 1) ≤ d) (hx : d < X) (hw : 0 < w)
    (h : b * d ^ 2 = a * X + w) (h₁ : 3 * X * w < a * K * (d ^ 2 - 1)) :
    b * d ^ 2 < 2 * a * X ∧ 2 * b * a ^ 3 * K ^ 2 < X ∧ w < a ^ 2 * K := by
  have hp : 0 < a * K := by positivity
  have ht : 2 * a ^ 2 * K < d := by nlinarith
  have hm : a * K < X := by
    have := mul_le_mul_of_nonneg_right (show a ≤ a ^ 2 by nlinarith) (show 0 ≤ K by omega)
    linarith
  have hx' : 0 < X := by omega
  have hd' : 0 < d := by linarith [show 0 ≤ a ^ 2 * K by positivity]
  have h₂ : b * d ^ 2 < 2 * a * X := by
    have : 2 * w < d ^ 2 := by
      apply lt_of_mul_lt_mul_left _ hp.le
      nlinarith only [h₁,mul_lt_mul_of_pos_right hm hw,hp,mul_pos hp hw]
    nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg d)]
  have hx₂ : 2 * b * a ^ 3 * K ^ 2 < X := by
    have hh := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ht (by positivity) (by decide : 2 ≠ 0))
      (show 0 < b by omega)
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2 * a by omega)
    linarith only [hh,h₂]
  refine ⟨h₂,hx₂,?_⟩
  have hu : d ^ 2 < 2 * a * X := lt_of_le_of_lt (le_mul_of_one_le_left (sq_nonneg _) hb) h₂
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2 * X by omega)
  linarith only [h₁,mul_lt_mul_of_pos_left hu hp,hp,mul_pos hx' hw]

theorem lock (ha : 1 ≤ a) (hb : 1 ≤ b) (hK : 8 ≤ K)
    (hx : 2 * b * a ^ 3 * K ^ 2 < X) (hw' : w < a ^ 2 * K)
    (h : b * d ^ 2 = a * X + w) (hy : 0 < y)
    (hy' : 3 * X * w + y = a * K * (d ^ 2 - 1)) (hy₂ : 5 * b * y < 2 * a * K * w) :
    3 * b * w = a ^ 2 * K ∧ b * y = a * K * (w - b) ∧ b < w ∧ 3 * w < 5 * b := by
  have hp : 0 < a * K := by positivity
  have hx' : 0 < X := by linarith [show 0 ≤ b * a ^ 3 * K ^ 2 by positivity]
  have hi : b * y + a * K * b - a * K * w = X * (a ^ 2 * K - 3 * b * w) := by
    linear_combination b * hy' + a * K * h
  have hlu : a * K * w < X := by
    have hh := mul_lt_mul_of_pos_left hw' hp
    linarith only [hh,hx,mul_le_mul_of_nonneg_right hb (show 0 ≤ a ^ 3 * K ^ 2 by positivity),
      show 0 ≤ a ^ 3 * K ^ 2 by positivity]
  have hhv : a * K * b < X := by
    have hh : 1 ≤ a ^ 2 * K := by
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) (by omega)
    linarith only [hx,mul_le_mul_of_nonneg_left hh (show 0 ≤ b * a * K by positivity),
      show 0 < b * a * K by positivity]
  have hby : 0 < b * y := by positivity
  have he : a ^ 2 * K - 3 * b * w = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl|hl
    · have := mul_le_mul_of_nonneg_left (show a ^ 2 * K - 3 * b * w ≤ -1 by omega) hx'.le
      linarith only [this,hi,hlu,hby,show 0 < a * K * b by positivity]
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ a ^ 2 * K - 3 * b * w by omega) hx'.le
      linarith only [this,hi,hhv,hy₂,hby]
  rw [he,mul_zero] at hi
  refine ⟨by linarith only [he],by linarith only [hi],?_,?_⟩
  · exact lt_of_mul_lt_mul_left (show a * K * b < a * K * w by linarith only [hi,hby]) hp.le
  · apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [hi,hy₂]

theorem unlock (ha : 1 ≤ a) (hb : 1 ≤ b) (hK : 8 ≤ K)
    (hx : 2 * b * a ^ 3 * K ^ 2 < X) (h : b * d ^ 2 = a * X + w)
    (hw : 3 * b * w = a ^ 2 * K) (hy : b * y = a * K * (w - b)) (hwb : b < w) (hwb' : 3 * w < 5 * b)
    (hz : 0 ≤ z) (hz' : 5 * X * y + z = (K - 3) * (d ^ 2 - 4) * w)
    (hz₂ : 7 * b * z ≤ 2 * a * K * y) : False := by
  have hp : 0 < a * K := by positivity
  have hh : y < a * K := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ b by omega)
    linarith only [hy,mul_lt_mul_of_pos_left (show w - b < b by omega) hp]
  have h₁ : 3 * (K - 3) * (4 * b - w) * w < 4 * a ^ 2 * K ^ 2 := by
    have hc : (4 * b - w) * w < 4 * b * w := by nlinarith
    have h₀ : 0 < (4 * b - w) * w := mul_pos (by omega) (by omega)
    linear_combination 3 * (mul_lt_mul_of_pos_left hc (show 0 < K by omega)) +
      9 * h₀ + 4 * K * hw
  have h₂ : b * z + (K - 3) * (4 * b - w) * w < 2 * a ^ 2 * K ^ 2 := by
    linarith only [h₁,hz₂,mul_lt_mul_of_pos_left hh hp,mul_nonneg (by omega : 0 ≤ b) hz]
  have hx' : 2 * a ^ 2 * K ^ 2 < X := by
    have h₃ : 1 ≤ b * a := one_le_mul_of_one_le_of_one_le hb ha
    linarith only [hx,mul_le_mul_of_nonneg_right h₃ (show 0 ≤ 2 * a ^ 2 * K ^ 2 by positivity)]
  have hc : 0 < b * z + (K - 3) * (4 * b - w) * w := by
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by omega) hz)
      (mul_pos (mul_pos (by omega) (by omega)) (by omega))
  have hi : b * z + (K - 3) * (4 * b - w) * w = a * X * ((K - 3) * w - 5 * K * (w - b)) := by
    linear_combination b * hz' + (K - 3) * w * h - 5 * X * hy
  have hx₀ : 0 < X := by omega
  have hh' : 0 < (K - 3) * w - 5 * K * (w - b) :=
    pos_of_mul_pos_right (hi ▸ hc : 0 < a * X * ((K - 3) * w - 5 * K * (w - b))) (by positivity)
  have := le_mul_of_one_le_right (show 0 ≤ a * X by positivity)
    (show 1 ≤ (K - 3) * w - 5 * K * (w - b) by omega)
  linarith only [hi,this,h₂,hx',le_mul_of_one_le_left hx₀.le ha]

end Erdos677.ShiftGap
