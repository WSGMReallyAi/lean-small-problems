module
public import LeanSmallProblems.BlackHoles.RotationTailPolar

/-! # Locating the two extra nodes and certifying their fifth-order signs -/
@[expose] public section
namespace RotationTwoWindows
open RotationTailPolar

theorem brackets {P Q R : ℝ} (hp : 1999 / 1000 ≤ P ∧ P ≤ 2126 / 1000)
    (hq : 3999 / 1000 ≤ Q ∧ Q ≤ 4001 / 1000)
    (hr : 5999 / 1000 ≤ R ∧ R ≤ 6001 / 1000) :
    slope P Q R (-(101 / 100)) < 0 ∧ 0 < slope P Q R (-(95 / 100)) ∧
    0 < slope P Q R (-(38 / 100)) ∧ slope P Q R (-(32 / 100)) < 0 := by
  unfold slope
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem scaled (P Q R A z : ℝ) :
    slope (P * A ^ 2) (Q * A) R (-A * z) = A ^ 2 * slope P Q R (-z) := by
  unfold slope
  ring

theorem offset (v P Q R A z : ℝ) :
    value v (P * A ^ 2) (Q * A) R (-A * z) =
      v + A ^ 3 * (3 * P * z - 3 * Q * z ^ 2 + R * z ^ 3) := by
  unfold value
  ring

theorem first_coordinate {z B : ℝ} (hb : 9999 / 10000 ≤ B ∧ B ≤ 1)
    (hz : 32 / 100 ≤ z ∧ z ≤ 38 / 100 ∨ 95 / 100 ≤ z ∧ z ≤ 101 / 100) :
    -(37 / 100) ≤ 2 * B * z - 1 ∧ 2 * B * z - 1 ≤ -(24 / 100) ∨
    89 / 100 ≤ 2 * B * z - 1 ∧ 2 * B * z - 1 ≤ 102 / 100 := by
  rcases hz with h | h
  · left
    constructor <;> nlinarith [h.1, h.2, hb.1, hb.2]
  right
  constructor <;> nlinarith [h.1, h.2, hb.1, hb.2]

theorem reciprocal {s z e : ℝ} (hz : 32 / 100 ≤ z ∧ z ≤ 101 / 100)
    (hs : -(37 / 100) ≤ s ∧ s ≤ -(24 / 100) ∨ 89 / 100 ≤ s ∧ s ≤ 102 / 100)
    (he : |e| ≤ 1 / 10) :
    -11 ≤ 1 / s - 2 / z + e ∧ 1 / s - 2 / z + e < 0 := by
  have h : 19 / 10 ≤ 2 / z ∧ 2 / z ≤ 63 / 10 := by
    rw [le_div_iff₀ (by linarith [hz.1]), div_le_iff₀ (by linarith [hz.1])]
    constructor <;> linarith
  have k : -(42 / 10) ≤ 1 / s ∧ 1 / s ≤ 12 / 10 := by
    rcases hs with hh | hh
    · rw [le_div_iff_of_neg (by linarith [hh.2]), div_le_iff_of_neg (by linarith [hh.2])]
      constructor <;> linarith
    rw [le_div_iff₀ (by linarith [hh.1]), div_le_iff₀ (by linarith [hh.1])]
    constructor <;> linarith
  constructor <;> linarith [(abs_le.mp he).1, (abs_le.mp he).2]

theorem product {A D M z : ℝ} (ha : 0 < A) (hd : |12 * A * D| ≤ 11)
    (hm : |12 * M| ≤ 102 / 100 * A) (hz : 74 / 100 ≤ z) :
    |D * M / z ^ 2| < 1 / 4 := by
  have h := mul_le_mul hd hm (abs_nonneg _) (by norm_num)
  rw [← abs_mul, show 12 * A * D * (12 * M) = (144 * A) * (D * M) by ring,
    abs_mul, abs_of_pos (by positivity : 0 < 144 * A)] at h
  have hu : |D * M| ≤ 8 / 100 := by
    apply le_of_mul_le_mul_left _ ha
    linarith
  rw [abs_div, abs_of_nonneg (sq_nonneg z), div_lt_iff₀ (by nlinarith)]
  nlinarith

theorem opposite_tests {c k a : ℝ} (hc : c < 0) (hk : k < 0) (ha : a < k) :
    c < 0 ∧ 0 < c / (1 - a / k) :=
  ⟨hc, div_pos_of_neg_of_neg hc (transverse_sign ha hk)⟩

/-- Difference between the two stationary levels after scaling. -/
theorem width {x y A r : ℝ} (ha : 0 < A) (hr : 5999 / 1000 ≤ r)
    (hx : 95 / 100 ≤ x) (hy : y ≤ 38 / 100) :
    A ^ 3 / 2 < r * (A * x - A * y) ^ 3 / 2 := by
  have hd : (57 / 100 : ℝ) ≤ x - y := by linarith
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 57 / 100) hd 3
  have hc : 1 < r * (x - y) ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ r)]
  nlinarith [mul_lt_mul_of_pos_left hc (by positivity : 0 < A ^ 3)]

theorem strict_ratio (j A B h : ℝ) (hb : B = 1 - j) :
    let p := 2 * j + 2 * B * A ^ 2
    let q := 4 * B ^ 2 * A - 4 * j ^ 2 * h
    let r := 8 * B ^ 3 - 2 + 8 * j ^ 3 * h ^ 2
    4 * r * p - 3 * q ^ 2 =
      j * (8 * r - 16 * B * (1 + B + B ^ 2) * A ^ 2 +
      64 * B * A ^ 2 * j ^ 2 * h ^ 2 + 96 * B ^ 2 * A * j * h - 48 * j ^ 3 * h ^ 2) := by
  subst B
  dsimp
  ring

/-- The sum and the cubic moment of an arbitrary finite signed tail. -/
theorem tail {ι : Type*} [Fintype ι] (w s : ι → ℝ) (L D X M : ℝ)
    (hs : ∀ i, s i ^ 2 = 1) (hm : ∑ i, w i * s i = M) (hp : 0 < M)
    (he : ∑ i, w i * (s i * L) = -(D * X)) :
    ∑ i, w i * (s i * L) ^ 3 = -(D ^ 3 / M ^ 2) * X ^ 3 := by
  simp_rw [← mul_assoc] at he
  rw [← Finset.sum_mul, hm] at he
  calc
    _ = ∑ i, w i * s i * L ^ 3 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow, show s i ^ 3 = s i by rw [pow_succ, hs, one_mul]]
      ring
    _ = M * L ^ 3 := by rw [← Finset.sum_mul, hm]
    _ = _ := multiplicity hp (by linarith : D * X = -M * L)

theorem depressed {r p q : ℝ} (hr : r ≠ 0) (v x : ℝ) :
    value v p q r (-q / r + x) = value v p q r (-q / r) +
      3 * (q ^ 2 - r * p) * x / r - r * x ^ 3 := by
  unfold value
  field_simp
  ring

theorem separation {r p q d : ℝ} (hr : r ≠ 0)
    (hd : q ^ 2 - r * p = d ^ 2) (v : ℝ) :
    value v p q r (-q / r + d / r) - value v p q r (-q / r + -d / r) =
      4 * d ^ 3 / r ^ 2 := by
  rw [depressed hr, depressed hr, hd]
  field_simp
  ring

theorem limiting (s : ℝ) :
    (4 * (9 / 2 : ℝ)) ^ 2 - 6 * (2 * s + 2 * (9 / 2) ^ 2) =
      12 * (27 / 4 - s) := by ring

end RotationTwoWindows
