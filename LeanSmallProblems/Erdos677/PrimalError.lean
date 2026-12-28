module

public import LeanSmallProblems.Erdos677.PrimalTrace

/-! # 互反式在真斜率处的二阶精度 -/

@[expose] public section
namespace Erdos677.PrimalError
open PrimalTrace

variable {K T Z C t x y u j h D E : ℝ}

theorem size (hT : 0 < T) (hK : 0 ≤ K) (hZ : 0 ≤ Z) (hy : T ≤ y)
    (hd : |D| ≤ Z) (he : |E| ≤ Z)
    (hj : K * |j| ≤ T * Z / 8) (hh : K * |h| ≤ T * Z / 8)
    (hD : D = u * y - j * x) (hE : E = j * y - h * x) :
    K * |det u j h| ≤ Z ^ 2 / 4 := by
  apply le_of_mul_le_mul_right _ (hT.trans_le hy)
  calc
    _ = K * |det u j h * y| := by rw [abs_mul, abs_of_pos (hT.trans_le hy),mul_assoc]
    _ = K * |h * D - j * E| := by rw [determinant hD hE]
    _ ≤ K * (|h * D| + |j * E|) := by gcongr; exact abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul,mul_add,← mul_assoc,← mul_assoc K]
      have ha := mul_le_mul hh hd (abs_nonneg _) (by positivity)
      have hb := mul_le_mul hj he (abs_nonneg _) (by positivity)
      nlinarith only [ha,hb,mul_le_mul_of_nonneg_right hy (sq_nonneg Z)]

theorem error_control (hT : 0 < T) (hZ : 0 ≤ Z) (hy : T ≤ y)
    (he : |E| ≤ Z) (hh : K * |h| ≤ T * Z / 8) (hδ : T * |t * y - x| ≤ 2 * K)
    (hE : E = j * y - h * x) : T * |j - t * h| ≤ 2 * Z := by
  have hp : T * (|t * y - x| * |h|) ≤ T * Z / 4 := by
    linarith only [mul_le_mul_of_nonneg_right hδ (abs_nonneg h),hh]
  apply le_of_mul_le_mul_left _ hT
  have hr : y * |j - t * h| ≤ Z + |t * y - x| * |h| := by
    rw [show y * |j - t * h| = |y * (j - t * h)| by rw [abs_mul,abs_of_pos (hT.trans_le hy)],
      show y * (j - t * h) = E - (t * y - x) * h by rw [hE]; ring]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    gcongr
  linarith only [hp,mul_le_mul_of_nonneg_left hr hT.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy (abs_nonneg (j - t * h))) hT.le,
    mul_nonneg hT.le hZ]

theorem small (hT : 0 < T) (hK : 0 ≤ K) (hZ : 0 ≤ Z)
    (ht : |t| ≤ 4) (hy : |y| ≤ 2 * T) (hd : |D| ≤ Z) (he : |E| ≤ Z)
    (hR : K * |det u j h| ≤ Z ^ 2 / 4)
    (hδ : T * |t * y - x| ≤ 2 * K)
    (hb : T * |j - t * h| ≤ 2 * Z)
    (hw : T ^ 3 * |defect u j h t| ≤ K * Z)
    (hc : T ^ 2 * |C * (t ^ 2 - 1) - 6 * t * y * (t * y - x)| ≤ 16 * K ^ 2)
    (hD : D = u * y - j * x) (hE : E = j * y - h * x) :
    T ^ 2 * |reciprocal (C * det u j h) D E t| ≤ 1000 * K * Z ^ 2 := by
  have h₀ : |t ^ 2 - 1| ≤ 17 := by
    apply (abs_sub _ _).trans
    rw [abs_pow,abs_one]
    nlinarith [abs_nonneg t]
  have h₁ : |D - t * E| ≤ 5 * Z := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    linarith [mul_le_mul ht he (abs_nonneg E) (by norm_num)]
  have h₂ : |t * D - E| ≤ 5 * Z := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    linarith [mul_le_mul ht hd (abs_nonneg D) (by norm_num)]
  have h₃ := mul_le_mul (mul_le_mul hc h₀ (abs_nonneg _) (by positivity))
    (le_refl |det u j h|) (abs_nonneg _) (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left hR hK
  have h₅ := mul_le_mul (mul_le_mul hw h₁ (abs_nonneg _) (by positivity))
    (show |t| ≤ 4 from ht) (abs_nonneg _) (by positivity)
  have h₆ := mul_le_mul (mul_le_mul (mul_le_mul hδ hb (by positivity) (by positivity))
    h₂ (abs_nonneg _) (by positivity)) ht (abs_nonneg _) (by positivity)
  rw [transfer C t hD hE]
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg T)).trans
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 6)]
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity))) (sq_nonneg T)).trans
  rw [abs_mul,abs_mul,abs_mul,abs_mul]
  have h₇ := mul_le_mul_of_nonneg_right hy
    (show 0 ≤ T ^ 2 * |defect u j h t| * |D - t * E| * |t| by positivity)
  linarith only [h₃,h₄,h₅,h₆,h₇,show 0 ≤ K * Z ^ 2 by positivity]

end Erdos677.PrimalError
