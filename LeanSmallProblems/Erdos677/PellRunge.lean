module

public import LeanSmallProblems.Erdos677.DualPell

/-!
# 两个首项相同的整数平方

若两个二次式在同一大整数处取平方值，平方根绝对值的差有界。
再对差平方一次，所得二次式的大整数根迫使它恒等为零。
-/

@[expose] public section
namespace Erdos677.PellRunge

variable {A B C b c z P Q h H : ℤ}

def height (B C b c : ℤ) := 2 * (1 + |B| + |C| + |b| + |c|)

def cutoff (H : ℤ) := (H + H ^ 2) ^ 2 + 4 * H ^ 3 + 2 * H

private theorem linear_bound (hz : 1 ≤ |z|) (x y : ℤ) :
    |x * z + y| ≤ (|x| + |y|) * |z| := by
  rw [add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_right (abs_nonneg _) hz)

private theorem vanish {x y : ℤ} (hxy : x * z + y = 0) (hy : |y| < |z|) :
    x = 0 ∧ y = 0 := by
  by_cases hx : x = 0
  · simp only [hx, zero_mul, zero_add] at hxy
    exact ⟨hx, hxy⟩
  have he := congrArg abs (eq_neg_of_add_eq_zero_left hxy)
  rw [abs_mul, abs_neg] at he
  have hx1 : 1 ≤ |x| := abs_pos.mpr hx
  have ht := le_mul_of_one_le_left (abs_nonneg z) hx1
  omega

private theorem small_gap (hA : 0 < A) (hH : H = height B C b c)
    (hz : H < |z|) (hp : P ^ 2 = A * z ^ 2 + B * z + C)
    (hq : Q ^ 2 = A * z ^ 2 + b * z + c) : |(|Q| - |P|)| ≤ H := by
  unfold height at hH
  have hB := le_abs_self B
  have hC := le_abs_self C
  have hb0 := le_abs_self b
  have hc0 := le_abs_self c
  have hB0 := neg_le_abs B
  have hC0 := neg_le_abs C
  have hb1 := neg_le_abs b
  have hc1 := neg_le_abs c
  have h1 : 1 ≤ |z| := by omega
  have h2 : |z| ≤ 2 * |P| := by
    have hl := neg_le_abs (B * z + C)
    have hb := linear_bound h1 B C
    have hx : 2 * (|B| + |C|) ≤ |z| := by omega
    have ha : 1 ≤ A := hA
    by_contra! hh
    nlinarith only [mul_le_mul_of_nonneg_right hx (abs_nonneg z),
      mul_le_mul_of_nonneg_right ha (sq_nonneg z), sq_abs z, sq_abs P, hp,
      hl, hb, sq_lt_sq' (show - |z| < 2 * |P| by have := abs_nonneg P; omega) hh, sq_nonneg P]
  have hd : (|Q| - |P|) * (|Q| + |P|) = (b - B) * z + (c - C) := by
    rw [mul_comm, ← sq_sub_sq, sq_abs, sq_abs]
    linear_combination hq - hp
  have hb := linear_bound h1 (b - B) (c - C)
  rw [← hd, abs_mul, abs_of_nonneg (add_nonneg (abs_nonneg Q) (abs_nonneg P))] at hb
  have ht : 2 * (|b - B| + |c - C|) ≤ H := by have := abs_sub b B; have := abs_sub c C; omega
  apply le_of_mul_le_mul_right _ (show 0 < |z| by omega)
  nlinarith only [hb, mul_le_mul_of_nonneg_right ht (abs_nonneg z),
    mul_le_mul_of_nonneg_left (show |z| ≤ 2 * (|Q| + |P|) by have := abs_nonneg Q; omega)
      (abs_nonneg (|Q| - |P|))]

private theorem cutoff_bounds (hH : H = height B C b c) (hh : |h| ≤ H) :
    |(c - C - h ^ 2) ^ 2 - 4 * h ^ 2 * C| ≤ cutoff H ∧
    |2 * (b - B) * (c - C - h ^ 2) - 4 * h ^ 2 * B| ≤ cutoff H := by
  unfold height at hH
  have hB := le_abs_self B
  have hC := le_abs_self C
  have hb0 := le_abs_self b
  have hc0 := le_abs_self c
  have hB0 := neg_le_abs B
  have hC0 := neg_le_abs C
  have hb1 := neg_le_abs b
  have hc1 := neg_le_abs c
  have h0 : 0 ≤ H := by omega
  have h2 : h ^ 2 ≤ H ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hh 2
  have ht : |c - C - h ^ 2| ≤ H + H ^ 2 := by rw [abs_le]; have := sq_nonneg h; omega
  have hw : |2 * (b - B)| ≤ H := by rw [abs_le]; omega
  have hw' : |2 * (b - B)| ≤ H + H ^ 2 := hw.trans (le_add_of_nonneg_right (sq_nonneg H))
  have hv (x : ℤ) (hx : |x| ≤ H) : |4 * h ^ 2 * x| ≤ 4 * H ^ 3 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 4 * h ^ 2 by positivity),
      show 4 * H ^ 3 = 4 * H ^ 2 * H by ring]
    exact mul_le_mul (by linarith) hx (abs_nonneg _) (by positivity)
  unfold cutoff
  constructor
  · apply (abs_sub _ _).trans
    rw [abs_pow]
    exact (add_le_add (pow_le_pow_left₀ (abs_nonneg _) ht 2) (hv C (by omega))).trans
      (le_add_of_nonneg_right (by omega))
  · apply (abs_sub _ _).trans
    rw [abs_mul, sq (H + H ^ 2)]
    exact (add_le_add (mul_le_mul hw' ht (abs_nonneg _) (by positivity)) (hv B (by omega))).trans
      (le_add_of_nonneg_right (by omega))

/-- 只要求第一个多项式的判别式非零。门槛与共同首项 A 无关。 -/
theorem rigidity (hA : 0 < A) (hF : B ^ 2 ≠ 4 * A * C)
    (hz : cutoff (height B C b c) < |z|)
    (hp : P ^ 2 = A * z ^ 2 + B * z + C) (hq : Q ^ 2 = A * z ^ 2 + b * z + c) :
    B = b ∧ C = c := by
  let H := height B C b c
  let h := |Q| - |P|
  have h0 : 0 ≤ H := by unfold H height; positivity
  have h1 : H < |z| := lt_of_le_of_lt (by
    change H ≤ cutoff H
    unfold cutoff
    nlinarith [sq_nonneg (H + H ^ 2), show 0 ≤ H ^ 3 by positivity]) hz
  have hh : |h| ≤ H := small_gap hA rfl h1 hp hq
  obtain ⟨he, hf⟩ := cutoff_bounds rfl hh (B := B) (C := C) (b := b) (c := c)
  have hg : (b - B) * z + (c - C - h ^ 2) = 2 * h * |P| := by
    dsimp only [h]
    linear_combination hp - hq - sq_abs Q + sq_abs P
  have heq : (((b - B) ^ 2 - 4 * h ^ 2 * A) * z +
      (2 * (b - B) * (c - C - h ^ 2) - 4 * h ^ 2 * B)) * z +
      ((c - C - h ^ 2) ^ 2 - 4 * h ^ 2 * C) = 0 := by
    linear_combination ((b - B) * z + (c - C - h ^ 2) + 2 * h * |P|) * hg +
      4 * h ^ 2 * (hp + sq_abs P)
  obtain ⟨hl, hc⟩ := vanish heq (he.trans_lt hz)
  obtain ⟨ha, hb⟩ := vanish hl (hf.trans_lt hz)
  have ht : (4 * h ^ 2) ^ 2 * (B ^ 2 - 4 * A * C) = 0 := by
    linear_combination - (2 * (b - B) * (c - C - h ^ 2) + 4 * h ^ 2 * B) * hb +
      4 * (c - C - h ^ 2) ^ 2 * ha + 16 * h ^ 2 * A * hc
  have hz0 : h = 0 := by
    by_contra hne
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hF) ht
  rw [hz0] at ha hc
  constructor <;> nlinarith

end Erdos677.PellRunge
