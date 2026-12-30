module

public import Mathlib

/-!
# 四个分离的实数在射影变换后的弦距

实矩阵作用于齐次坐标 (x,1)，变换后允许一个点位于无穷远。
-/

@[expose] public section
namespace Erdos677.CriticalSeparation

structure Matrix2 where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

noncomputable def det (A : Matrix2) := A.a * A.d - A.b * A.c

noncomputable def top (A : Matrix2) (x : ℝ) := A.a * x + A.b
noncomputable def bot (A : Matrix2) (x : ℝ) := A.c * x + A.d

noncomputable def len (A : Matrix2) (x : ℝ) := Real.sqrt (top A x ^ 2 + bot A x ^ 2)

noncomputable def chord (A : Matrix2) (x y : ℝ) :=
  |top A x * bot A y - top A y * bot A x| / (len A x * len A y)

theorem wedge (A : Matrix2) (x y : ℝ) :
    top A x * bot A y - top A y * bot A x = det A * (x - y) := by
  unfold top bot det
  ring

theorem len_pos {A : Matrix2} (h : det A ≠ 0) (x : ℝ) : 0 < len A x := by
  apply Real.sqrt_pos.mpr
  have h' : A.a * bot A x - A.c * top A x ≠ 0 := by
    convert h using 1
    unfold top bot det
    ring
  by_cases e : top A x = 0
  · have hb : bot A x ≠ 0 := by
      intro hb
      simp [e, hb] at h'
    positivity
  · positivity

theorem chord_le {A : Matrix2} (h : det A ≠ 0) (x y : ℝ) : chord A x y ≤ 1 := by
  rw [chord, div_le_iff₀ (mul_pos (len_pos h x) (len_pos h y)), one_mul]
  apply le_of_sq_le_sq _ (mul_pos (len_pos h x) (len_pos h y)).le
  rw [sq_abs, mul_pow, len, len, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith only [sq_nonneg (top A x * top A y + bot A x * bot A y)]

/-- 交比的交叉相乘形式，点重合时也成立。 -/
theorem cross (A : Matrix2) (x y z w : ℝ) :
    chord A x y * chord A z w * (|x - z| * |y - w|) =
    chord A x z * chord A y w * (|x - y| * |z - w|) := by
  simp only [chord, wedge, abs_mul, div_eq_mul_inv, mul_inv_rev]
  ring

lemma close {x y : ℝ} (h : |x| ≤ |y| / 2) :
    |y| / 2 ≤ |x - y| ∧ |x - y| ≤ 3 * |y| / 2 := by
  have he := abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm y x] at he
  constructor
  · linarith
  · linarith [abs_sub x y]

theorem separated {A : Matrix2} (h : det A ≠ 0) {x y z w t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) (hz : z ≠ 0) (hw : w ≠ 0)
    (hxy : |x| ≤ t * |y|) (hyz : |y| ≤ t * |z|) (hzw : |z| ≤ t * |w|) :
    chord A x y * chord A z w ≤ 9 * t := by
  have hx := hxy.trans (mul_le_mul_of_nonneg_right ht' (abs_nonneg y))
  have hy := hyz.trans (mul_le_mul_of_nonneg_right ht' (abs_nonneg z))
  have hb := hzw.trans (mul_le_mul_of_nonneg_right ht' (abs_nonneg w))
  have hxz := (close (x := x) (y := z) (by linarith [abs_nonneg z])).1
  have hyw := (close (x := y) (y := w) (by linarith [abs_nonneg w])).1
  have p : 0 < |x - z| * |y - w| :=
    mul_pos ((half_pos (abs_pos.mpr hz)).trans_le hxz) ((half_pos (abs_pos.mpr hw)).trans_le hyw)
  apply le_of_mul_le_mul_right _ p
  rw [cross]
  have h1 : chord A x z * chord A y w ≤ 1 := by
    simpa using mul_le_mul (chord_le h x z) (chord_le h y w)
      (show 0 ≤ chord A y w by unfold chord len; positivity) zero_le_one
  apply (mul_le_of_le_one_left (by positivity) h1).trans
  have h2 := (close (x := x) (y := y) (by linarith)).2
  have h3 := (close (x := z) (y := w) (by linarith)).2
  have h4 : |x - y| ≤ 3 * t * |x - z| := by
    nlinarith only [h2, hyz, mul_le_mul_of_nonneg_left hxz ht]
  have h5 : |z - w| ≤ 3 * |y - w| := by linarith
  exact (mul_le_mul h4 h5 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))

end Erdos677.CriticalSeparation
