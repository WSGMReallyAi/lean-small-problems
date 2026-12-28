module

public import LeanSmallProblems.Erdos677.PrimalBend

/-! # 最短行的实数误差转移

令 V 为行长乘以带端点的平方，E 为带端点的平方除以 k²。
用缩放后的不等式避免给曲率单独设下界。
-/

@[expose] public section
namespace Erdos677.PrimalEstimate
open PrimalAxis PrimalBend
variable {C d n a b c N x y r T V E K : ℝ}

theorem unscale (hE : 1 ≤ E) {w h : ℝ} (he : |w| * E ≤ h) : |w| ≤ h :=
  (le_mul_of_one_le_right (abs_nonneg _) hE).trans he

theorem square (hE : 1 ≤ E) (hV : 0 ≤ V) (hr : 1 ≤ r)
    (ht : |d * traceError C a b c N r| * E ≤ 104 * V)
    (hf : |tilt C d n a b c r| ≤ 81 * V)
    (ha : |8 * d * n * C ^ 2 * b * r * form a b c r| ≤ 2048 * V ^ 2)
    (hz : |4 * r * ((n - d) * C * (a + c) + 3 * d * N)| ≤ 640 * E * V) :
    |quad C d n a b c N| ≤ 30000 * V ^ 2 := by
  have h₁ := unscale hE ht
  have h₂ : |4 * r * ((n - d) * C * (a + c) + 3 * d * N) + d * traceError C a b c N r| ≤
      E * (744 * V) := by
    apply (abs_add_le _ _).trans
    nlinarith [mul_nonneg (sub_nonneg.mpr hE) hV]
  have h₃ : |4 * r ^ 2 * quad C d n a b c N| ≤ 120000 * V ^ 2 := by
    rw [square_id]
    apply (abs_add_le _ _).trans
    apply (add_le_add_left (abs_sub _ _) _).trans
    rw [abs_neg, abs_pow, abs_mul (d * traceError C a b c N r)]
    have ho := mul_le_mul_of_nonneg_left h₂ (abs_nonneg (d * traceError C a b c N r))
    rw [← mul_assoc] at ho
    have hp := ho.trans (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 744 * V))
    have hs := pow_le_pow_left₀ (abs_nonneg _) hf 2
    nlinarith [sq_nonneg V]
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4 * r ^ 2)] at h₃
  nlinarith [mul_le_mul_of_nonneg_right (show 4 ≤ 4 * r ^ 2 by nlinarith)
    (abs_nonneg (quad C d n a b c N))]

theorem axis {u v : ℝ} (hT : 0 < T)
    (hy : |y| ≤ 2 * T) (hδ : |r * y - x| * E ≤ 2 * T)
    (hv : |v| ≤ 50 * E * V) (hr : 2 * |u - r * v| ≤ 185 * V) :
    |u * y - v * x| ≤ 285 * T * V := by
  rw [(small_pair x y r u v 0).1]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul_of_nonneg_right hy (abs_nonneg (u - r * v))
  have h₂ := mul_le_mul_of_nonneg_left hr hT.le
  have h₃ := mul_le_mul_of_nonneg_left hv (abs_nonneg (r * y - x))
  have hV : 0 ≤ V := by linarith [abs_nonneg (u - r * v)]
  have h₄ := mul_le_mul_of_nonneg_right hδ hV
  linarith

theorem pair (hE : 1 ≤ E) (hT : 0 < T) (hr : 1 ≤ r)
    (hy : |y| ≤ 2 * T) (hδ : |r * y - x| * E ≤ 2 * T)
    (ht : |d * traceError C a b c N r| * E ≤ 104 * V)
    (hf : |tilt C d n a b c r| ≤ 81 * V)
    (hm : |mid C d b| ≤ 50 * E * V) (hw : |right C d n a c N| ≤ 50 * E * V) :
    |first C d n a b c N x y| ≤ 285 * T * V ∧
    |second C d n a b c N x y| ≤ 285 * T * V := by
  have h₁ := unscale hE ht
  constructor
  · apply axis hT hy hδ hm
    have he := congrArg abs (left_id C d n a b c N r)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * r)] at he
    have hh := abs_sub (d * traceError C a b c N r) (tilt C d n a b c r)
    nlinarith [mul_le_mul_of_nonneg_right hr (abs_nonneg (left C d n a c N - r * mid C d b))]
  · unfold second
    apply axis hT hy hδ hw
    have he := congrArg abs (right_id C d n a b c N r)
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
    have hh := abs_sub (-(d * traceError C a b c N r)) (tilt C d n a b c r)
    rw [abs_neg] at hh
    linarith

end Erdos677.PrimalEstimate
