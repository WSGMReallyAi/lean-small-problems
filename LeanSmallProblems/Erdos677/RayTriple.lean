module

public import LeanSmallProblems.Erdos677.RayMixedRead

/-!
# 三个方向的整数行列式关系

理想误差为常数时，三个行列式满足一个六次恒等式。
允许独立误差，并在每一次乘法中保留误差界。
-/

@[expose] public section
namespace Erdos677.Ray

def tripleForm {α : Type*} [CommRing α] (d e f : α) : α :=
  (f + d + e) * (f + d - e) * (f - d + e) * (f - d - e)

noncomputable def idealMinor (M x y : ℝ) : ℝ := M * (y / x - x / y)

/-- 消去两个连续高度比。 -/
theorem triple_identity {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (M : ℝ) :
    let d := idealMinor M x y
    let e := idealMinor M y z
    let f := idealMinor M x z
    M ^ 2 * tripleForm d e f = (d * e * f) ^ 2 := by
  dsimp [tripleForm, idealMinor]
  field_simp
  ring

/-- 大小界和绝对误差分别记录。 -/
structure PairBound (x y H E : ℝ) : Prop where
  left : |x| ≤ H
  right : |y| ≤ H
  err : |x - y| ≤ E

variable {x y u v H K E F : ℝ}

theorem PairBound.add (h : PairBound x y H E) (g : PairBound u v K F) :
    PairBound (x + u) (y + v) (H + K) (E + F) where
  left := (abs_add_le _ _).trans (add_le_add h.left g.left)
  right := (abs_add_le _ _).trans (add_le_add h.right g.right)
  err := by
    rw [show x + u - (y + v) = (x - y) + (u - v) by ring]
    exact (abs_add_le _ _).trans (add_le_add h.err g.err)

theorem PairBound.sub (h : PairBound x y H E) (g : PairBound u v K F) :
    PairBound (x - u) (y - v) (H + K) (E + F) where
  left := (abs_sub _ _).trans (add_le_add h.left g.left)
  right := (abs_sub _ _).trans (add_le_add h.right g.right)
  err := by
    rw [show x - u - (y - v) = (x - y) - (u - v) by ring]
    exact (abs_sub _ _).trans (add_le_add h.err g.err)

theorem PairBound.mul (h : PairBound x y H E) (g : PairBound u v K F) :
    PairBound (x * u) (y * v) (H * K) (E * K + H * F) where
  left := by
    rw [abs_mul]
    exact mul_le_mul h.left g.left (abs_nonneg _) ((abs_nonneg _).trans h.left)
  right := by
    rw [abs_mul]
    exact mul_le_mul h.right g.right (abs_nonneg _) ((abs_nonneg _).trans h.right)
  err := by
    rw [show x * u - y * v = (x - y) * u + y * (u - v) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul h.err g.left (abs_nonneg _) ((abs_nonneg _).trans h.err))
      (mul_le_mul h.right g.err (abs_nonneg _) ((abs_nonneg _).trans h.right))

/-- 对整数行列式和理想行列式作比较，无需已知任何碰撞方程。 -/
theorem triple_error {d e f a b c M : ℝ} (hd : PairBound d a H E)
    (he : PairBound e b H E) (hf : PairBound f c H E)
    (hid : M ^ 2 * tripleForm a b c = (a * b * c) ^ 2) :
    |M ^ 2 * tripleForm d e f - (d * e * f) ^ 2| ≤
      (324 * M ^ 2 * H ^ 3 + 6 * H ^ 5) * E := by
  have hl : |tripleForm d e f - tripleForm a b c| ≤ 324 * H ^ 3 * E := by
    have h := ((((hf.add hd).add he).mul ((hf.add hd).sub he)).mul
      ((hf.sub hd).add he)).mul ((hf.sub hd).sub he)
    exact h.err.trans (le_of_eq (by ring))
  have hu : |(d * e * f) ^ 2 - (a * b * c) ^ 2| ≤ 6 * H ^ 5 * E := by
    have h := (hd.mul he).mul hf
    rw [sq,sq]
    exact (h.mul h).err.trans (le_of_eq (by ring))
  have ht := abs_sub_le (M ^ 2 * tripleForm d e f) (M ^ 2 * tripleForm a b c) ((d * e * f) ^ 2)
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg M), hid, abs_sub_comm ((a * b * c) ^ 2)] at ht
  exact ht.trans ((add_le_add (mul_le_mul_of_nonneg_left hl (sq_nonneg _)) hu).trans
    (le_of_eq (by ring)))

theorem triple_ne_zero {d e f : ℤ} {M : ℝ} (h : Irrational (M ^ 2))
    (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) :
    M ^ 2 * tripleForm (d : ℝ) e f ≠ ((d : ℝ) * e * f) ^ 2 := by
  intro heq
  have hx : M ^ 2 * (tripleForm d e f : ℤ) = (((d * e * f) ^ 2 : ℤ) : ℝ) := by
    simpa only [tripleForm, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_pow] using heq
  have hn : (↑(tripleForm d e f) : ℝ) ≠ 0 := by
    intro hh
    rw [hh,mul_zero] at hx
    have hne : (d * e * f) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hd he) hf)
    exact (show (((d * e * f) ^ 2 : ℤ) : ℝ) ≠ 0 by exact_mod_cast hne) hx.symm
  apply h
  refine ⟨(↑((d * e * f) ^ 2 : ℤ) : ℚ) / ↑(tripleForm d e f), ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
  exact ((eq_div_iff hn).mpr hx).symm

/-- 两个粗读数代入同一行列式，首阶 ξ 消去。 -/
theorem minor_error {X Y ξ M J Z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hm : 0 ≤ M)
    (hz₁ : y / x ≤ Z) (hz₂ : x / y ≤ Z)
    (h₁ : |X * x - ξ * x ^ 2 + M| ≤ J)
    (h₂ : |Y * y - ξ * y ^ 2 + M| ≤ J) :
    PairBound (Y * x - X * y) (idealMinor M x y) (2 * (M + J) * Z) (2 * J * Z) := by
  have hj := (abs_nonneg _).trans h₁
  have hz := (div_pos hy hx).le.trans hz₁
  have he : |Y * x - X * y - idealMinor M x y| ≤ 2 * J * Z := by
    rw [show Y * x - X * y - idealMinor M x y =
      (Y * y - ξ * y ^ 2 + M) * (x / y) - (X * x - ξ * x ^ 2 + M) * (y / x) by
      unfold idealMinor
      field_simp
      ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (div_pos hx hy), abs_of_pos (div_pos hy hx)]
    exact (add_le_add (mul_le_mul h₂ hz₂ (div_pos hx hy).le hj)
      (mul_le_mul h₁ hz₁ (div_pos hy hx).le hj)).trans (le_of_eq (by ring))
  have hi : |idealMinor M x y| ≤ 2 * M * Z := by
    unfold idealMinor
    rw [abs_mul, abs_of_nonneg hm]
    have hh := abs_sub (y / x) (x / y)
    rw [abs_of_pos (div_pos hy hx), abs_of_pos (div_pos hx hy)] at hh
    exact (mul_le_mul_of_nonneg_left (hh.trans (add_le_add hz₁ hz₂)) hm).trans (le_of_eq (by ring))
  refine ⟨?_, by linarith only [hi, mul_nonneg hj hz], he⟩
  have hb := abs_add_le (Y * x - X * y - idealMinor M x y) (idealMinor M x y)
  rw [sub_add_cancel] at hb
  linarith only [he, hi, hb]

/-- 每三个不同的粗读数产生一个严格非零的六次余量。 -/
theorem triple_window {d e f : ℤ} {M z : ℝ} (h : Irrational (M ^ 2))
    (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h₁ : PairBound d (idealMinor M x y) H E) (h₂ : PairBound e (idealMinor M y z) H E)
    (h₃ : PairBound f (idealMinor M x z) H E) :
    let L := M ^ 2 * tripleForm (d : ℝ) e f - ((d : ℝ) * e * f) ^ 2
    0 < |L| ∧ |L| ≤ (324 * M ^ 2 * H ^ 3 + 6 * H ^ 5) * E :=
  ⟨abs_pos.mpr (sub_ne_zero.mpr (triple_ne_zero h hd he hf)),
    triple_error h₁ h₂ h₃ (triple_identity hx hy hz M)⟩

/-- 子空间定理所用四个线性型的乘积，只需控制一个带常数项的误差。 -/
theorem four_form_bound {X Y ξ M δ : ℝ} (hm : 0 ≤ M)
    (he : |X * Y - ξ * Y ^ 2 + M| ≤ δ) :
    |Y ^ 2 * (X * Y - ξ * Y ^ 2 + M) * (X ^ 2 - 2 * ξ * X * Y + ξ ^ 2 * Y ^ 2)| ≤
      δ * (M + δ) ^ 2 := by
  have ht : |X * Y - ξ * Y ^ 2| ≤ M + δ := by
    have h := abs_sub (X * Y - ξ * Y ^ 2 + M) M
    rw [add_sub_cancel_right, abs_of_nonneg hm] at h
    linarith only [h,he]
  rw [show Y ^ 2 * (X * Y - ξ * Y ^ 2 + M) * (X ^ 2 - 2 * ξ * X * Y + ξ ^ 2 * Y ^ 2) =
    (X * Y - ξ * Y ^ 2 + M) * (X * Y - ξ * Y ^ 2) ^ 2 by ring, abs_mul, abs_pow]
  exact mul_le_mul he (pow_le_pow_left₀ (abs_nonneg _) ht _) (by positivity)
    ((abs_nonneg _).trans he)

end Erdos677.Ray
