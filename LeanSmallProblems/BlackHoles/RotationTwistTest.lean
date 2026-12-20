module
public import LeanSmallProblems.BlackHoles.RotationTwistBudget
public import LeanSmallProblems.BlackHoles.RotationTwistSquare

/-! # Sufficient matrix test and the single-row obstruction for this logarithm -/
@[expose] public section
noncomputable section
namespace RotationTwistTest
open RotationTwistBudget

variable {ι : Type*} [Fintype ι]

/-- On oriented indices, take e to be the negative part of the off-label interaction. -/
theorem finite_lower (e : ι → ι → ℝ) (g s p : ι → ℝ) (z : ℝ)
    (hs : ∀ i j, e i j = e j i) (he : ∀ i j, 0 ≤ e i j)
    (hg : ∀ i, 1 ≤ g i) (hu : ∀ i, g i ≤ 4) :
    let a := fun i => gap (g i) (s i) (p i) z
    let b := fun i => d (g i) (s i) * (p i) ^ 2
    let E := fun i => ∑ j, e i j
    (∑ i, ((1 - 12 * E i) * a i + (4 - g i - 34 * E i) * b i)) ≤
    (∑ i, (a i + (4 - g i) * b i)) -
      ∑ i, ∑ j, 2 * e i j * (d (g i) (s i) * (p j) ^ 2) := by
  intro a b E
  have ht : (∑ i, ∑ j, 2 * e i j * (d (g i) (s i) * (p j) ^ 2)) ≤
      ∑ i, E i * (12 * a i + 34 * b i) := by
    unfold E
    rw [← sum_cross e a b hs]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_left
      (cross (hg i) (hu i) (hg j) (hu j) (s i) (p i) (s j) (p j) z)
      (mul_nonneg (by norm_num) (he i j))
  rw [le_sub_iff_add_le]
  refine (add_le_add le_rfl ht).trans ?_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  exact le_of_eq (by ring)

theorem positive_reserve {g E : ℝ} (hg : 1 ≤ g) (hu : g ≤ 4) (he : 0 ≤ E)
    (hb : E = 0 ∨ 40 * E < 4 - g) :
    0 < 1 - 12 * E ∧ 0 ≤ 4 - g - 34 * E ∧
      (4 - g - 34 * E = 0 → g = 4 ∧ E = 0) := by
  have H := reserve (r := g - 1) he (by linarith) (by linarith)
    (by rw [show 3 - (g - 1) = 4 - g by ring]; exact hb)
  rw [show 3 - (g - 1) = 4 - g by ring] at H
  refine ⟨H.1, H.2.1, fun hz => ?_⟩
  obtain ⟨h,k⟩ := H.2.2 hz
  exact ⟨by linarith,k⟩

/-- q=1, p=0, x=1, y=t, twice the twist derivative is -1.
The two Cartan squares are set to zero. -/
theorem obstruction {g t : ℝ} (hg : 4 < g) (ht : t ^ 2 < (g - 4) / (1 + g)) :
    gap g 1 1 (-1) + (4 - g) * d g 1 * 1 ^ 2 +
      gap g t 0 (-1) + (4 - g) * d g t * 0 ^ 2 < 0 := by
  have hp : 0 < g := by linarith
  have h : 0 < 1 + g * t ^ 2 := by positivity
  have ha : 0 < 1 + g := by positivity
  have h1 : gap g t 0 (-1) ≤ g * t ^ 2 := by
    unfold gap
    field_simp
    nlinarith [show 0 ≤ g * t ^ 4 by positivity, show 0 ≤ g ^ 2 * t ^ 4 by positivity]
  have hz : gap g 1 1 (-1) = 0 := by simp [gap]
  have h2 : (4 - g) * d g 1 = -(g * ((g - 4) / (1 + g))) := by
    unfold d
    norm_num
    ring
  rw [hz,h2]
  linarith [mul_lt_mul_of_pos_left ht hp]

end RotationTwistTest
