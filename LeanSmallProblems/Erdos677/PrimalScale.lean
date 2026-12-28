module

public import LeanSmallProblems.Erdos677.PrimalBound

/-! # 将二阶选行的三个坐标上界和读数误差传给行长定理 -/

@[expose] public section
namespace Erdos677.PrimalScale
open PrimalAxis PrimalBend PrimalBound
variable {C d n a b c N r x y T V E K l : ℝ}

theorem trace (hK : 1 ≤ K) (hC : |C| ≤ K) (hr : |r| ≤ 4)
    (hf : 16 * K ^ 2 * |form a b c r| ≤ l)
    (he : |readError C a b N r| ≤ 12 * l) :
    |traceError C a b c N r| ≤ 13 * l := by
  unfold traceError
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₁ : 2 * |C| * |r| * |form a b c r| ≤ 2 * K ^ 2 * 4 * |form a b c r| := by
    have hc : |C| ≤ K ^ 2 := by nlinarith
    gcongr
  linarith [abs_nonneg (readError C a b N r)]

theorem angle (hK : 1 ≤ K) (hC : |C| ≤ K) (hn : |n| ≤ 8 * K) (hr : |r| ≤ 4)
    (hf : 16 * K ^ 2 * |form a b c r| ≤ l)
    (hw : K * |bend d n a b r| ≤ 80 * V) (hv : 4 * l ≤ V) :
    |tilt C d n a b c r| ≤ 81 * V := by
  unfold tilt
  rw [mul_sub]
  apply (abs_sub _ _).trans
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₁ : |C| * (2 * |n| * |r| * |form a b c r|) ≤
      K * (2 * (8 * K) * 4 * |form a b c r|) := by gcongr
  have h₂ := mul_le_mul_of_nonneg_right hC (abs_nonneg (bend d n a b r))
  linarith

theorem coeff (hK : 1 ≤ K) (hC : |C| ≤ K) (hd : |d| ≤ 8 * K) (hn : |n| ≤ 8 * K)
    (hg : |n - d| ≤ 8 * K) (hr : |r| ≤ 4)
    (hb : K ^ 2 * |b| ≤ E * V)
    (hu : K ^ 2 * |a + c| ≤ E * V) (hw : K ^ 2 * |a - c| ≤ E * V)
    (hN : |N| * K ≤ E * V) :
    |4 * r * ((n - d) * C * (a + c) + 3 * d * N)| ≤ 640 * E * V ∧
    |mid C d b| ≤ 50 * E * V ∧ |right C d n a c N| ≤ 50 * E * V := by
  have h₁ (z u : ℝ) (hz : |z| ≤ 8 * K) (hu' : K ^ 2 * |u| ≤ E * V) :
      |z * C * u| ≤ 8 * E * V := by
    simp only [abs_mul]
    calc
      _ ≤ 8 * K * K * |u| := by gcongr
      _ ≤ _ := by linarith
  have h₂ : |3 * d * N| ≤ 24 * E * V := by
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    calc
      _ ≤ 3 * (8 * K) * |N| := by gcongr
      _ ≤ _ := by linarith
  have h₃ : 0 ≤ E * V := (by positivity : 0 ≤ K ^ 2 * |b|).trans hb
  refine ⟨?_,?_,?_⟩
  · have h₄ := (abs_add_le _ _).trans (add_le_add (h₁ _ _ hg hu) h₂)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 4)) h₄
      (abs_nonneg _) (by norm_num)).trans
    linarith
  · unfold mid
    rw [neg_mul,neg_mul,abs_neg]
    linarith [h₁ _ _ hd hb]
  · unfold right
    rw [mul_sub, ← mul_assoc d C, show d * (3 * N) = 3 * d * N by ring]
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_sub _ _) (h₁ _ _ hn hw)).trans
    linarith [h₁ _ _ hd hu]

theorem fourth (hK : 1 ≤ K) (hC : |C| ≤ K) (hd : |d| ≤ 8 * K) (hn : |n| ≤ 8 * K)
    (hr : |r| ≤ 4) (hf : 16 * K ^ 2 * |form a b c r| ≤ l)
    (hb : K ^ 2 * |b| ≤ E * V) (hv : K * E * l = V) :
    |8 * d * n * C ^ 2 * b * r * form a b c r| ≤ 2048 * V ^ 2 := by
  have h₁ : E * V * l ≤ V ^ 2 := by
    have hl : 0 ≤ l := (by positivity : 0 ≤ 16 * K ^ 2 * |form a b c r|).trans hf
    have hp : 0 ≤ E * V := (by positivity : 0 ≤ K ^ 2 * |b|).trans hb
    calc
      _ ≤ K * (E * V * l) := le_mul_of_one_le_left (mul_nonneg hp hl) hK
      _ = V ^ 2 := by linear_combination V * hv
  have h₂ := mul_le_mul hb hf (by positivity) ((by positivity : 0 ≤ K ^ 2 * |b|).trans hb)
  simp only [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 8)]
  calc
    _ ≤ 8 * (8 * K) * (8 * K) * K ^ 2 * |b| * 4 * |form a b c r| := by gcongr
    _ ≤ _ := by linarith [sq_nonneg V]

end Erdos677.PrimalScale
