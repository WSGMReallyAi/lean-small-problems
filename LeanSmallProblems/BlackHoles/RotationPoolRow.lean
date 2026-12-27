module
public import LeanSmallProblems.BlackHoles.RotationVectorBridge

/-! # Mixing the common central logarithm with individual field logarithms -/
@[expose] public section
noncomputable section
namespace RotationPoolRow

/-- τ weights the independent logarithms. σ is a lower bound after changing denominators. -/
structure Test {ι : Type*} (G : ι → ι → ℝ) (b : ℝ) (τ σ : ι → ℝ) : Prop where
  pos : 0 < b
  top : b ≤ 2
  diag : ∀ i, 0 ≤ G i i
  cap : ∀ i, G i i ≤ 3 + b
  nonneg : ∀ i, 0 ≤ σ i
  weight : ∀ i, σ i ≤ τ i
  scale : ∀ i, 4 * σ i ≤ (1 + G i i) * τ i
  strong : ∀ i, τ i * (G i i - 3) ≤ 4 - b
  weak : ∀ i, G i i < 3 → 50 ≤ τ i
  left : ∀ i j, i ≠ j → 4 ≤ (1 + σ i) * (1 + G i j)
  right : ∀ i j, i ≠ j → 2 ≤ (1 + σ i) * (1 - G i j)

def frac (D x : ℝ) := (1 + D) * x ^ 2 / (1 + (1 + D) * x ^ 2)

def row (D τ x p z : ℝ) :=
  τ * ((1 + D) * (p + 2 * x * z) ^ 2 / (1 + (1 + D) * x ^ 2)
    + (3 - D) * frac D x * p ^ 2)

/-- A weak row can pay its opposite longitudinal deficit using at most t z².
The t's sum to at most one, independently of the number of fields. -/
theorem weakRow {D τ t : ℝ} (hd : 0 ≤ D) (hl : D ≤ 3) (hw : 50 ≤ τ)
    (ht : 0 ≤ t) (hu : t ≤ 1) (x p z : ℝ) :
    2 * (3 - D) * t * p ^ 2 ≤ row D τ x p z + t * z ^ 2 := by
  have e := sub_nonneg.mpr hl
  have m : τ * (1 + D) ≥ 50 := by nlinarith
  have et : (3 - D) * t ≤ 3 := by nlinarith
  have l : 2 * (3 - D) * t * (25 + D) ≤ τ * (1 + D) * (3 - D) := by
    have : 2 * t * (25 + D) ≤ τ * (1 + D) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right this e]
  have h : p ^ 2 ≤ (p + 2 * x * z) ^ 2 + 24 * x ^ 2 * p ^ 2 + z ^ 2 / 6 := by
    linarith only [sq_nonneg (12 * x * p + z), sq_nonneg (x * z)]
  have hh : 0 < 1 + (1 + D) * x ^ 2 := by positivity
  unfold row frac
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * (3 - D) * t by positivity),
    mul_le_mul_of_nonneg_right (show 2 * (3 - D) * t ≤ τ * (1 + D) by linarith)
      (sq_nonneg (p + 2 * x * z)), mul_le_mul_of_nonneg_right l (sq_nonneg (x * p)),
    mul_le_mul_of_nonneg_right (show (3 - D) * t ≤ 3 * t by nlinarith) (sq_nonneg z),
    show 0 ≤ t * (1 + D) * x ^ 2 * z ^ 2 by positivity]

theorem rowBound {D τ t b : ℝ} (hd : 0 ≤ D) (hw : 0 ≤ τ)
    (hs : τ * (D - 3) ≤ 4 - b) (hb : b ≤ 2) (hl : D < 3 → 50 ≤ τ)
    (ht : 0 ≤ t) (hu : t ≤ 1) (x p z : ℝ) :
    2 * (3 - D) * t * p ^ 2 + (4 - b) * (1 - frac D x) * p ^ 2 ≤
      row D τ x p z + (4 - b) * p ^ 2 + t * z ^ 2 := by
  have hf : 0 ≤ frac D x := by unfold frac; positivity
  by_cases h : D < 3
  · linarith only [weakRow hd h.le (hl h) ht hu x p z,
      mul_nonneg (mul_nonneg (show 0 ≤ 4 - b by linarith) hf) (sq_nonneg p)]
  unfold row
  linarith only [mul_le_mul_of_nonneg_right hs (mul_nonneg hf (sq_nonneg p)),
    show 0 ≤ τ * ((1 + D) * (p + 2 * x * z) ^ 2 / (1 + (1 + D) * x ^ 2)) by positivity,
    show 0 ≤ (D - 3) * t * p ^ 2 from mul_nonneg
      (mul_nonneg (by linarith) ht) (sq_nonneg p), mul_nonneg ht (sq_nonneg z)]

theorem changeWeight {D τ σ w x : ℝ} (hd : 0 ≤ D) (hs : 0 ≤ σ) (ht : σ ≤ τ)
    (hk : 4 * σ ≤ (1 + D) * τ) (hw : 1 + 4 * x ^ 2 ≤ w) :
    4 * σ * x ^ 2 ≤ w * τ * frac D x := by
  have hw' : 0 < w := by nlinarith
  have h : 0 < 1 + (1 + D) * x ^ 2 := by positivity
  have t := hs.trans ht
  unfold frac
  rw [← mul_div_assoc, le_div_iff₀ h]
  linarith only [mul_le_mul_of_nonneg_right hw
      (show 0 ≤ τ * (1 + D) * x ^ 2 by positivity),
    mul_le_mul_of_nonneg_right hk (sq_nonneg x),
    mul_le_mul_of_nonneg_right ht (show 0 ≤ (1 + D) * x ^ 4 by positivity)]

end RotationPoolRow
