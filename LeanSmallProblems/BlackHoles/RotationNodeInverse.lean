module
public import LeanSmallProblems.BlackHoles.RotationDecision
public import Mathlib.Tactic.FieldSimp

/-! # The transverse inverse at a node of the two-constraint cubic -/
@[expose] public section
namespace RotationNodeInverse

variable {ι : Type*} (s : Finset ι) (p y : ι → ℝ)

noncomputable def corr (x m a : ℝ) : ℝ := x ^ 2 - m + a * (x⁻¹ - x)

theorem transverse (x m a : ℝ) (h : x ≠ 0) :
    x * corr x m a = x ^ 3 - m * x + a * (1 - x ^ 2) := by
  unfold corr
  field_simp

theorem mean {a m : ℝ} (h₀ : ∑ i ∈ s, p i = 1)
    (h₁ : ∑ i ∈ s, p i * y i = 0) (h₂ : ∑ i ∈ s, p i * (y i) ^ 2 = 1)
    (ha : a * (∑ i ∈ s, p i * (y i)⁻¹) = m - 1) :
    ∑ i ∈ s, p i * corr (y i) m a = 0 := by
  calc
    _ = ∑ i ∈ s, (p i * (y i) ^ 2 - m * p i +
        a * (p i * (y i)⁻¹ - p i * y i)) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold corr
        ring
    _ = 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, Finset.sum_sub_distrib, h₀, h₁, h₂, sub_zero, ha]
        ring

theorem orthogonal {a m : ℝ} (h : ∀ i ∈ s, y i ≠ 0) (h₀ : ∑ i ∈ s, p i = 1)
    (h₁ : ∑ i ∈ s, p i * y i = 0) (h₂ : ∑ i ∈ s, p i * (y i) ^ 2 = 1)
    (h₃ : ∑ i ∈ s, p i * (y i) ^ 3 = 0) :
    ∑ i ∈ s, p i * y i * corr (y i) m a = 0 := by
  calc
    _ = ∑ i ∈ s, (p i * (y i) ^ 3 - m * (p i * y i) +
        a * (p i - p i * (y i) ^ 2)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [mul_assoc, transverse _ _ _ (h i hi)]
        ring
    _ = 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, Finset.sum_sub_distrib, h₀, h₁, h₂, h₃]
        ring

theorem moment {a m : ℝ} (h : ∀ i ∈ s, y i ≠ 0)
    (h₂ : ∑ i ∈ s, p i * (y i) ^ 2 = 1)
    (h₃ : ∑ i ∈ s, p i * (y i) ^ 3 = 0)
    (h₄ : ∑ i ∈ s, p i * (y i) ^ 4 = m) :
    ∑ i ∈ s, p i * (y i) ^ 3 * corr (y i) m a =
      (∑ i ∈ s, p i * (y i) ^ 5) - a * (m - 1) := by
  calc
    _ = ∑ i ∈ s, (p i * (y i) ^ 5 - m * (p i * (y i) ^ 3) +
        a * (p i * (y i) ^ 2 - p i * (y i) ^ 4)) := by
        apply Finset.sum_congr rfl
        intro i hi
        unfold corr
        have he := h i hi
        field_simp
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, Finset.sum_sub_distrib, h₂, h₃, h₄]
        ring

theorem fourth {a m : ℝ} (h : ∀ i ∈ s, y i ≠ 0)
    (h₁ : ∑ i ∈ s, p i * y i = 0) (h₂ : ∑ i ∈ s, p i * (y i) ^ 2 = 1)
    (h₃ : ∑ i ∈ s, p i * (y i) ^ 3 = 0)
    (h₄ : ∑ i ∈ s, p i * (y i) ^ 4 = m) :
    ∑ i ∈ s, p i * (y i) ^ 2 * corr (y i) m a = 0 := by
  calc
    _ = ∑ i ∈ s, (p i * (y i) ^ 4 - m * (p i * (y i) ^ 2) +
        a * (p i * y i - p i * (y i) ^ 3)) := by
        apply Finset.sum_congr rfl
        intro i hi
        unfold corr
        have he := h i hi
        field_simp
    _ = 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, Finset.sum_sub_distrib, h₁, h₂, h₃, h₄]
        ring

end RotationNodeInverse
