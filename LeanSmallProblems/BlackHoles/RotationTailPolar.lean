module
public import LeanSmallProblems.BlackHoles.RotationDecision
public import Mathlib.Tactic.FieldSimp

/-! # Polar of the binary cubic left by a symmetric pair of charges -/
@[expose] public section
namespace RotationTailPolar

noncomputable def value (v p q r t : ℝ) := v - 3 * p * t - 3 * q * t ^ 2 - r * t ^ 3
noncomputable def axis (v p q t : ℝ) := v - 2 * p * t - q * t ^ 2
noncomputable def slope (p q r t : ℝ) := -p - 2 * q * t - r * t ^ 2

theorem euler (v p q r t : ℝ) :
    axis v p q t + t * slope p q r t = value v p q r t := by
  unfold axis slope value
  ring

theorem polar {p q r a : ℝ} (h : slope p q r a = 0) (v t : ℝ) :
    axis v p q t + a * slope p q r t =
      value v p q r a - (q + r * a) * (t - a) ^ 2 := by
  unfold axis slope value at *
  linear_combination (2 * t - 2 * a) * h

theorem tilt_gap {v p q r a : ℝ} (h : slope p q r a = 0)
    (hs : q + r * a ≤ 0) (hv : 0 < value v p q r a) (t : ℝ) :
    0 < axis v p q t + a * slope p q r t := by
  rw [polar h]
  exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg hs (sq_nonneg _)).trans_lt hv)

theorem tilt_boundary {v p q r a k t : ℝ} (h : slope p q r a = 0)
    (hs : q + r * a ≤ 0) (hv : value v p q r a = 0)
    (hk : a < k) (ht : 0 < slope p q r t) :
    0 < axis v p q t + k * slope p q r t := by
  have he := polar h v t
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hs (sq_nonneg (t - a)),
    mul_pos (sub_pos.mpr hk) ht]

theorem wall_value {p q r t : ℝ} (h : slope p q r t = 0) (v : ℝ) :
    value v p q r t = v + t ^ 2 * (3 * q + 2 * r * t) := by
  unfold value slope at *
  linear_combination 3 * t * h

theorem discriminant (p q r t : ℝ) :
    (q + r * t) ^ 2 + r * slope p q r t = q ^ 2 - r * p := by
  unfold slope
  ring

theorem order {p q r a b : ℝ} (ha : slope p q r a = 0)
    (hb : slope p q r b = 0) (hne : a ≠ b) (v : ℝ) :
    value v p q r b - value v p q r a = r * (b - a) ^ 3 / 2 := by
  have h : 2 * q + r * (a + b) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    unfold slope at *
    linarith
  unfold value slope at *
  linear_combination 3 * (b - a) * ha - 3 / 2 * (b - a) ^ 2 * h

theorem aligned {v p q r : ℝ} (hr : 0 < r)
    (hp : 3 * q ^ 2 < 4 * r * p) {t : ℝ} (ht : t < 0) :
    v < value v p q r t := by
  have hk : 0 < 3 * p + 3 * q * t + r * t ^ 2 := by
    apply pos_of_mul_pos_right _ hr.le
    nlinarith [sq_nonneg (2 * r * t + 3 * q)]
  unfold value
  nlinarith [mul_neg_of_neg_of_pos ht hk]

theorem mixed {v p q t : ℝ} (hq : 0 < q) (hv : q * v + p ^ 2 < 0) :
    axis v p q t < 0 := by
  apply neg_of_mul_neg_right _ hq.le
  unfold axis
  nlinarith [sq_nonneg (p + q * t)]

theorem pair {v p q t d : ℝ} (hv : v ≤ 0) (h : 0 < axis v p q t)
    (hz : t * d = 0) : d = 0 := by
  rcases mul_eq_zero.mp hz with ht | hd
  · simp [axis, ht] at h
    linarith
  exact hd

/-- The obstruction in the gap and at its endpoints uses a covector
with positive axis and transverse components. -/
theorem obstruction {v p q r a k t d : ℝ}
    (hv : v ≤ 0) (ha : slope p q r a = 0) (hs : q + r * a ≤ 0)
    (hf : 0 ≤ value v p q r a) (hk : a ≤ k) (hn : k < 0)
    (strict : 0 < value v p q r a ∨ a < k)
    (hX : 0 < axis v p q t) (hd : t * d = 0)
    (ht : axis v p q t + k * (slope p q r t + 2 * d ^ 2) = 0) : False := by
  rw [pair hv hX hd] at ht
  have ht' : 0 < slope p q r t := by
    by_contra! h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hn.le h]
  have he := polar ha v t
  have hw := mul_nonpos_of_nonpos_of_nonneg hs (sq_nonneg (t - a))
  rcases strict with h | h
  · nlinarith [mul_le_mul_of_nonneg_right hk ht'.le]
  nlinarith [mul_lt_mul_of_pos_right h ht']

theorem expand (w k A B V X t d : ℝ) :
    w * (X - k * t) ^ 3 - (A * X + 2 * B * t) ^ 3 +
      (t + d) ^ 3 + (t - d) ^ 3 - V * X ^ 3 =
      (w - A ^ 3 - V) * X ^ 3 - 3 * (w * k + 2 * B * A ^ 2) * X ^ 2 * t -
      3 * (4 * B ^ 2 * A - w * k ^ 2) * X * t ^ 2 -
      (8 * B ^ 3 - 2 + w * k ^ 3) * t ^ 3 + 6 * t * d ^ 2 := by ring

theorem multiplicity {x c w m : ℝ} (hm : 0 < m) (hw : w * x = -m * c) :
    m * c ^ 3 = -(w ^ 3 / m ^ 2) * x ^ 3 := by
  have h : c = -(w * x) / m := (eq_div_iff hm.ne').mpr (by linarith)
  rw [h]
  field_simp


theorem transverse_sign {a k : ℝ} (h : a < k) (hk : k < 0) :
    1 - a / k < 0 := by
  have := (lt_div_iff_of_neg hk).mpr (show a < 1 * k by linarith)
  linarith

end RotationTailPolar
