module

public import LeanSmallProblems.CHSH.SpinBlade

/-! # Four-column Gram determinant and changes within pairs -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Tilt
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Laplace expansion in the first row and column. -/
def gram4 (x y z w : E) :=
  ⟪x, x⟫ * gram3 y z w -
  ⟪x, y⟫ ^ 2 * (⟪z, z⟫ * ⟪w, w⟫ - ⟪z, w⟫ ^ 2) -
  ⟪x, z⟫ ^ 2 * (⟪y, y⟫ * ⟪w, w⟫ - ⟪y, w⟫ ^ 2) -
  ⟪x, w⟫ ^ 2 * (⟪y, y⟫ * ⟪z, z⟫ - ⟪y, z⟫ ^ 2) +
  2 * ⟪x, y⟫ * ⟪x, z⟫ * (⟪y, z⟫ * ⟪w, w⟫ - ⟪y, w⟫ * ⟪z, w⟫) +
  2 * ⟪x, y⟫ * ⟪x, w⟫ * (⟪y, w⟫ * ⟪z, z⟫ - ⟪y, z⟫ * ⟪z, w⟫) +
  2 * ⟪x, z⟫ * ⟪x, w⟫ * (⟪z, w⟫ * ⟪y, y⟫ - ⟪y, z⟫ * ⟪y, w⟫)

lemma volume_eq {x y z w : E} (hx : ⟪x, x⟫ = 1)
    (hy : ⟪x, y⟫ = 0) (hw : ⟪x, w⟫ = 0) :
    volumeSq x y z w = gram4 x y z w := by
  simp only [volumeSq, gram4, gram3, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm x y, real_inner_comm x z, hx, hy, hw]
  ring

lemma swap12 (x y z w : E) : gram4 y x z w = gram4 x y z w := by
  unfold gram4 gram3
  rw [real_inner_comm x y]
  ring

lemma swap23 (x y z w : E) : gram4 x z y w = gram4 x y z w := by
  unfold gram4 gram3
  rw [real_inner_comm y z]
  ring

lemma swap34 (x y z w : E) : gram4 x y w z = gram4 x y z w := by
  unfold gram4 gram3
  rw [real_inner_comm z w]
  ring

lemma turn (x y z w : E) : gram4 z w x y = gram4 x y z w := by
  rw [swap23 z x w y, swap12 x z w y, swap34 x z y w, swap23 x y z w]

lemma shear (x y z w : E) (a b : ℝ) :
    gram4 (a • x + b • y) y z w = a ^ 2 * gram4 x y z w := by
  simp only [gram4, gram3, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm x y]
  ring

lemma change_pair (x y z w : E) (a b c d : ℝ) :
    gram4 (a • x + b • y) (c • x + d • y) z w =
      (a * d - b * c) ^ 2 * gram4 x y z w := by
  by_cases ha : a = 0
  · rw [ha, zero_smul, zero_add, ← zero_add (b • y), ← zero_smul ℝ x, swap12]
    have eq : (0:ℝ) • x + b • y = b • y + (0:ℝ) • x := add_comm _ _
    rw [eq]
    by_cases hb : b = 0
    · simp [hb, gram4, gram3]
    have e : c • x + d • y = c • x + (d / b) • (b • y + (0:ℝ) • x) := by
      rw [zero_smul, add_zero, smul_smul, div_mul_cancel₀ _ hb]
    rw [e, shear, swap12, shear, swap12]
    ring
  have e : c • x + d • y = ((a * d - b * c) / a) • y + (c / a) • (a • x + b • y) := by
    rw [smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ ha, add_left_comm, ← add_smul]
    rw [show (a * d - b * c) / a + c / a * b = d by field_simp; ring]
  rw [e, swap12, shear, swap12, shear]
  field_simp

lemma change_both (x y z w : E) (a b c d : ℝ) :
    gram4 x y (a • z + b • w) (c • z + d • w) =
      (a * d - b * c) ^ 2 * gram4 x y z w := by
  rw [turn, change_pair, turn]

end CHSH.Quantum.Tilt
