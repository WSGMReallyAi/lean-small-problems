module
public import LeanSmallProblems.BlackHoles.RotationAxisSpread

/-! # A shorter horizontal competitor for pure central motion with drift -/
@[expose] public section
noncomputable section
namespace RotationAxisShortcut

theorem saving {A l d x : ℝ} (hu : l ^ 2 + d ^ 2 = 1) (hx : 0 < x)
    (hs : x < 1) (h : A ^ 2 * x < 2 * (A * l - d - 1)) :
    √((l - A * x) ^ 2 + (d + x) ^ 2) + x < 1 := by
  have h₁ := Real.sq_sqrt (show 0 ≤ (l - A * x) ^ 2 + (d + x) ^ 2 by positivity)
  have h₂ : (√((l - A * x) ^ 2 + (d + x) ^ 2)) ^ 2 < (1 - x) ^ 2 := by
    linarith only [hu, h₁, mul_lt_mul_of_pos_right h hx]
  nlinarith [Real.sqrt_nonneg ((l - A * x) ^ 2 + (d + x) ^ 2)]

theorem choose {A l d : ℝ} (hu : l ^ 2 + d ^ 2 = 1) (h : 1 + d < A * l) :
    ∃ x : ℝ, 0 < x ∧ √((l - A * x) ^ 2 + (d + x) ^ 2) + x < 1 := by
  have hpos : 0 < A * l - d - 1 := by linarith
  obtain ⟨x, hx, he⟩ := exists_between
    (show (0 : ℝ) < min 1 ((A * l - d - 1) / (1 + A ^ 2)) from
      lt_min zero_lt_one (div_pos hpos (by positivity)))
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp he
  rw [lt_div_iff₀ (by positivity : 0 < 1 + A ^ 2)] at h₂
  exact ⟨x, hx, saving hu hx h₁ (by linarith)⟩

theorem normalized {A : ℝ} (ha : 0 < A) (hb : 3 < A ^ 2) :
    ∃ l d : ℝ, 0 < l ∧ 0 < d ∧ l ^ 2 + d ^ 2 = 1 ∧
      A * d = l ∧ 1 + d < A * l := by
  let b := √(1 + A ^ 2)
  have hp : 0 < b := by unfold b; positivity
  have hs : b ^ 2 = 1 + A ^ 2 := Real.sq_sqrt (by positivity)
  have h : b < A ^ 2 - 1 := by
    have hh : b ^ 2 < (A ^ 2 - 1) ^ 2 := by
      linarith only [hs, mul_pos (sq_pos_of_pos ha) (sub_pos.mpr hb)]
    nlinarith
  refine ⟨A / b, 1 / b, by positivity, by positivity, ?_, ?_, ?_⟩
  · field_simp
    linarith
  · ring
  · field_simp
    linarith

theorem compatible {A : ℝ} (ha : 0 < A) (hb : 1 + √2 < A) :
    let l := (A ^ 2 - 1) / (1 + A ^ 2)
    let d := 2 * A / (1 + A ^ 2)
    0 < l ∧ 0 < d ∧ l ^ 2 + d ^ 2 = 1 ∧
    l ≤ A * d ∧ 1 + d < A * l ∧ d = A * (1 - l) := by
  have hs : 2 < (A - 1) ^ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have ht : 0 < A ^ 2 - 1 := by nlinarith
  dsimp only
  refine ⟨by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    nlinarith
  · field_simp
    linarith only [mul_pos (show 0 < A + 1 by linarith) (sub_pos.mpr hs)]
  · field_simp
    ring

theorem finite_gap {c R b : ℝ} (h : b < 2 * (1 - c) * R) :
    2 * c * R + b < 2 * R := by linarith

end RotationAxisShortcut
