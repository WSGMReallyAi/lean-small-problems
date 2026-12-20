module
public import LeanSmallProblems.BlackHoles.RotationFourthFold

/-! # Exact signs at coalescing nodes and the obstructed charge path -/
@[expose] public section
namespace RotationPuncture

theorem quartic {k q b : ℝ} (hk : 418 / 1000 ≤ k ∧ k ≤ 419 / 1000)
    (hq : 33 / 100 ≤ q ∧ q ≤ 334 / 1000) (hb : k + b * q = 0) :
    -(127 / 100) < b ∧ b < -(125 / 100) := by
  constructor
  · by_contra! he
    nlinarith [mul_le_mul_of_nonneg_right he (show 0 ≤ q by linarith [hq.1])]
  by_contra! he
  nlinarith [mul_le_mul_of_nonneg_right he (show 0 ≤ q by linarith [hq.1])]

theorem sign_test {D T W P K : ℝ} (he : D * T = W * P + K)
    (hw : |W| ≤ 7) (hp : |P| ≤ 1 / 4) (hk : K ≤ -(9 / 5)) :
    D * T ≤ -(1 / 20) := by
  have h := mul_le_mul hw hp (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h
  linarith [(abs_le.mp h).2]

theorem sign_transfer {r D T C : ℝ} (h : D * T < 0) (hd : 0 < r * D)
    (hc : C < 0) : 0 < r * (4 * T / C) := by
  rw [← mul_div_assoc]
  apply div_pos_of_neg_of_neg _ hc
  have h' := mul_neg_of_pos_of_neg hd h
  by_contra! hn
  nlinarith [mul_nonneg hn (sq_nonneg D)]

/-- The three non-cancelling values are r, 1, -L, with signed multiplicities n,w,m. -/
theorem moments {r L w m n D M : ℝ} (hr : r ≠ 0) (hl : L ≠ 0)
    (h₁ : n * r + w - m * L = 0) (h₃ : n * r ^ 3 + w - m * L ^ 3 = 0)
    (hd : 12 * D = n / r + w - m / L) (hm : 12 * M = n * r ^ 5 + w - m * L ^ 5) :
    12 * D * r * L ^ 2 = n * (r ^ 2 - 1) * (r ^ 2 - L ^ 2) ∧
    12 * M = n * r * (r ^ 2 - 1) * (r ^ 2 - L ^ 2) := by
  constructor
  · rw [hd]
    field_simp
    linear_combination (r * L ^ 2 + r) * h₁ - r * h₃
  rw [hm]
  linear_combination (L ^ 2 + 1) * h₃ - L ^ 2 * h₁

theorem product {D M r L P : ℝ} (hr : r ≠ 0)
    (hd : 12 * D * r * L ^ 2 = P) (hm : 12 * M = r * P) :
    144 * L ^ 2 * (D * M) = P ^ 2 := by
  apply mul_left_cancel₀ hr
  linear_combination (12 * M) * hd + P * hm

theorem product_bound {L P z V : ℝ} (h : 144 * L ^ 2 * V = P ^ 2)
    (hp : |P| ≤ 31 / 10) (hl : 99 / 100 ≤ L) (hz : 74 / 100 ≤ z) :
    |V / z ^ 2| ≤ 1 / 4 := by
  have he : 98 / 100 ≤ L ^ 2 := by nlinarith
  have hv : 0 ≤ V := by
    by_contra! hn
    nlinarith [mul_neg_of_pos_of_neg (show 0 < L ^ 2 by linarith) hn]
  have hu : V ≤ 1 / 10 := by
    nlinarith [(abs_le.mp hp).1, (abs_le.mp hp).2, mul_le_mul_of_nonneg_right he hv]
  rw [abs_div, abs_of_nonneg hv, abs_of_nonneg (sq_nonneg _), div_le_iff₀ (by nlinarith)]
  nlinarith

theorem threshold {b w n m t L : ℝ} (hb : 0 < 1 + b) (hn : n ≠ 0) (hm : m ≠ 0)
    (ht : n * (1 + b) * t = -b * w) (hl : m * (1 + b) * L = w) :
    (L ^ 2 + b * t ^ 2) / (1 + b) = w ^ 2 / (1 + b) ^ 3 * (1 / m ^ 2 + b ^ 3 / n ^ 2) := by
  have ht' : t = -b * w / (n * (1 + b)) :=
    (eq_div_iff (mul_ne_zero hn hb.ne')).mpr (by linarith)
  have hl' : L = w / (m * (1 + b)) :=
    (eq_div_iff (mul_ne_zero hm hb.ne')).mpr (by linarith)
  rw [ht', hl']
  field_simp

noncomputable def path (a t : ℝ) := t ^ 3 * (a - t)

theorem maximum (a t : ℝ) :
    path a t ≤ 27 * a ^ 4 / 256 := by
  have h := RotationFourthFold.least a (-t)
  unfold RotationFourthFold.charge at h
  unfold path
  linarith

theorem attained (a : ℝ) : path a (3 * a / 4) = 27 * a ^ 4 / 256 := by
  unfold path
  ring

theorem missing {ρ : ℝ} (hp : 0 < ρ) (t : ℝ) : path 0 t ≠ ρ := by
  have h := maximum 0 t
  linarith

theorem small_box {a t R : ℝ} (ht : |t| ≤ R) :
    path a t ≤ R ^ 3 * |a| := by
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht 3) (abs_nonneg a)
  rw [← abs_pow, ← abs_mul] at h
  unfold path
  nlinarith [le_abs_self (t ^ 3 * a), sq_nonneg (t ^ 2)]

end RotationPuncture
