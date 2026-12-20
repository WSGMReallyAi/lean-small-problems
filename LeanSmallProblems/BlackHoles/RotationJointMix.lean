module
public import LeanSmallProblems.BlackHoles.RotationJointLog

/-! # A uniform interior estimate and the other rows -/
@[expose] public section
noncomputable section
namespace RotationJointMix
open RotationJointLog

theorem uniformQ {r : ℝ} (h : 1 ≤ r) (j : r ≤ 2) (x u p q z : ℝ) :
    (2 - r) * W r x u * (q ^ 2 + z ^ 2) ≤ 4 * remQ (4 * r) r x u p q z := by
  have h₀ : 0 ≤ r - 1 := by linarith
  have h₁ : 0 ≤ 2 - r := by linarith
  have hr : 0 ≤ r := by linarith
  have hs : 0 ≤ 1 - (r - 1) ^ 2 := by nlinarith
  have hq : q ^ 2 ≤ 2 * (q - 2 * (r - 1) * x * z) ^ 2 + 8 * x ^ 2 * z ^ 2 := by
    linarith only [sq_nonneg (q - 4 * (r - 1) * x * z),
      show 0 ≤ (1 - (r - 1) ^ 2) * x ^ 2 * z ^ 2 by positivity]
  unfold W remQ
  linarith only [mul_le_mul_of_nonneg_left hq h₁,
    show 0 ≤ (r - 1) * x ^ 2 * p ^ 2 by positivity,
    show 0 ≤ r * (q - 2 * (r - 1) * x * z) ^ 2 by positivity,
    show 0 ≤ (2 - r) * x ^ 2 * q ^ 2 by positivity,
    show 0 ≤ r * (2 - r) * u ^ 2 * q ^ 2 by positivity,
    show 0 ≤ (5 * r - 2) * z ^ 2 from mul_nonneg (by linarith) (sq_nonneg _),
    show 0 ≤ (16 * r - 12) * (2 - r) * x ^ 2 * z ^ 2 from
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) h₁) (sq_nonneg _)) (sq_nonneg _),
    show 0 ≤ r * (2 - r) * u ^ 2 * z ^ 2 by positivity]

theorem coercive {r : ℝ} (h : 1 ≤ r) (j : r ≤ 2) (x y u v p q z X Y T S : ℝ) :
    (2 - r) * (p ^ 2 + q ^ 2 + 2 * z ^ 2) ≤
    lap (4 * r) r x u p q z X T + lap (4 * r) r y v q p (-z) Y S := by
  have hr : 0 < r := by linarith
  have aux (a b c d e L M : ℝ) :
      4 * (c ^ 2 - d ^ 2) + (2 - r) * (d ^ 2 + e ^ 2) ≤ lap (4 * r) r a b c d e L M := by
    have hw : 0 < W r a b := by unfold W; positivity
    apply le_trans _ (lower hr (4 * r) a b c d e L M)
    apply add_le_add le_rfl
    rw [le_div_iff₀ hw]
    linarith only [uniformQ h j a b c d e]
  linarith only [aux x u p q z X T, aux y v q p (-z) Y S]

def actual (g r x u p q z X T D R C E : ℝ) :=
  8 * ((p - X) ^ 2 + X ^ 2 + x ^ 2 * (g * p ^ 2 + (2 - g) * q ^ 2 + 2 * z ^ 2 + C) +
    2 * x * z * q) +
  8 * r * ((z + D - 2 * x * q - T) ^ 2 + T ^ 2 +
    2 * u ^ 2 * (p ^ 2 + q ^ 2 + 2 * z ^ 2 + E) +
    u * (4 * X * q + 4 * z * x * p - 2 * p * q + 2 * R))

theorem shift (g r x u p q z X T D R C E : ℝ) :
    actual g r x u p q z X T D R C E - second g r x u p q (z + D) X T =
    8 * (x ^ 2 * (C + 2 * (z ^ 2 - (z + D) ^ 2)) - 2 * x * D * q) +
    8 * r * (u ^ 2 * (2 * E + 4 * (z ^ 2 - (z + D) ^ 2)) + u * (2 * R - 4 * D * x * p)) := by
  unfold actual second
  ring

theorem absorb {c B H f E p q z D L : ℝ} (hc : 0 < c)
    (hd : D ^ 2 ≤ B * f) (he : E ≤ H * f + 2 * z ^ 2)
    (h : c * (p ^ 2 + q ^ 2 + 2 * (z + D) ^ 2) ≤
      L + c / 4 * (p ^ 2 + q ^ 2 + 2 * z ^ 2) + B * f) :
    c / 8 * (p ^ 2 + q ^ 2 + 2 * z ^ 2 + E) ≤ L + (B + 2 * c * B + c / 8 * H) * f := by
  linarith only [h, mul_le_mul_of_nonneg_left hd hc.le, mul_le_mul_of_nonneg_left he hc.le,
    mul_nonneg hc.le (sq_nonneg (z + 2 * D)), mul_nonneg hc.le (sq_nonneg p),
    mul_nonneg hc.le (sq_nonneg q)]

end RotationJointMix
