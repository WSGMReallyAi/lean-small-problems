module
public import LeanSmallProblems.BlackHoles.RotationVectorBridge

/-! # The half-integer Carleman gap for spherical modes -/
@[expose] public section
noncomputable section
namespace RotationSeedGap

def weight (N : ℕ) : ℝ := (N : ℝ) + 1 / 2

/-- Factorization of the squared modulus, also valid away from the chosen weights. -/
theorem factor (s l ξ : ℝ) :
    (ξ ^ 2 + (s + l) ^ 2) * (ξ ^ 2 + (s - l - 1) ^ 2) =
      (s ^ 2 - s - l * (l + 1) - ξ ^ 2) ^ 2 + ((1 - 2 * s) * ξ) ^ 2 := by
  ring

theorem separation (N ℓ : ℕ) :
    (1 : ℝ) / 4 ≤ (weight N - (ℓ : ℝ) - 1) ^ 2 := by
  unfold weight
  rcases le_or_gt N ℓ with h | h
  · have le : (N : ℝ) ≤ ℓ := by exact_mod_cast h
    nlinarith only [le, sq_nonneg ((N : ℝ) - ℓ)]
  · have le : (ℓ : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt h
    nlinarith only [le, sq_nonneg ((N : ℝ) - ℓ - 1)]

/-- The constant 1/20 is attained at the zeroth mode and frequency. -/
theorem sharpGap (N ℓ : ℕ) (ξ : ℝ) :
    (1 + weight N ^ 2 + (ℓ : ℝ) * (ℓ + 1) + ξ ^ 2) / 20 ≤
      (ξ ^ 2 + (weight N + ℓ) ^ 2) * (ξ ^ 2 + (weight N - ℓ - 1) ^ 2) := by
  have h : 1 / 4 ≤ ξ ^ 2 + (weight N - ℓ - 1) ^ 2 :=
    (separation N ℓ).trans (le_add_of_nonneg_left (sq_nonneg _))
  have step := mul_le_mul_of_nonneg_left h
    (add_nonneg (sq_nonneg ξ) (sq_nonneg (weight N + ℓ)))
  apply le_trans _ step
  unfold weight
  have pn : 0 ≤ (N : ℝ) := by positivity
  have pl : 0 ≤ (ℓ : ℝ) := by positivity
  nlinarith only [pn, pl, mul_nonneg pn pl, sq_nonneg (N : ℝ),
    sq_nonneg (ℓ : ℝ), sq_nonneg ξ]

theorem gap (N ℓ : ℕ) (ξ : ℝ) :
    (1 + weight N ^ 2 + (ℓ : ℝ) * (ℓ + 1) + ξ ^ 2) / 32 ≤
      (ξ ^ 2 + (weight N + ℓ) ^ 2) * (ξ ^ 2 + (weight N - ℓ - 1) ^ 2) := by
  apply le_trans _ (sharpGap N ℓ ξ)
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)

theorem symbolGap (N ℓ : ℕ) (ξ : ℝ) :
    (1 + weight N ^ 2 + (ℓ : ℝ) * (ℓ + 1) + ξ ^ 2) / 32 ≤
      (weight N ^ 2 - weight N - (ℓ : ℝ) * (ℓ + 1) - ξ ^ 2) ^ 2 +
        ((1 - 2 * weight N) * ξ) ^ 2 := by
  rw [← factor]
  exact gap N ℓ ξ

end RotationSeedGap
