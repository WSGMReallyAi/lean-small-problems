module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith

/-! # Weighted channel compression and consistent field substitution -/
@[expose] public section
noncomputable section
namespace RotationChargeGroups
open scoped RealInnerProductSpace

variable {I A V : Type*} [Fintype I] [Fintype A]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def center (u : I → V) (p : A → I → ℝ) (a : A) : V := ∑ i, p a i • u i

def block (u : I → V) (p : A → I → ℝ) (i : I) (b : A) : ℝ :=
  ∑ j, p b j * ⟪u i, u j⟫

omit [Fintype A] in
theorem block_eq (u : I → V) (p : A → I → ℝ) (i : I) (b : A) :
    block u p i b = ⟪u i, center u p b⟫ := by
  simp [block, center, inner_sum, real_inner_smul_right]

omit [Fintype A] in
theorem average_block (u : I → V) (p : A → I → ℝ) (a b : A) :
    (∑ i, p a i * block u p i b) = ⟪center u p a, center u p b⟫ := by
  simp_rw [block_eq]
  unfold center
  rw [sum_inner]
  simp_rw [real_inner_smul_left]

omit [Fintype A] in
theorem compatible (u : I → V) (p : A → I → ℝ) (g : I → A)
    (unit : ∀ a, ∑ i, p a i = 1) (support : ∀ a i, g i ≠ a → p a i = 0) :
    (∀ i j, g i = g j → ∀ b, block u p i b = block u p j b) ↔
    (∀ i b, ⟪u i - center u p (g i), center u p b⟫ = 0) := by
  simp only [inner_sub_left, sub_eq_zero]
  constructor
  · intro h i b
    rw [← block_eq, ← average_block]
    calc
      _ = ∑ j, p (g i) j * block u p i b := by rw [← Finset.sum_mul, unit, one_mul]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases e : g j = g i
        · rw [h i j e.symm]
        rw [support _ _ e, zero_mul, zero_mul]
  intro h i j he b
  rw [block_eq, block_eq, h, h j, he]

theorem exponent (u : I → V) (p : A → I → ℝ) (g : I → A)
    (h : ∀ i b, ⟪u i - center u p (g i), center u p b⟫ = 0)
    (i : I) (c : A → ℝ) :
    ⟪u i, ∑ b, c b • center u p b⟫ =
    ⟪center u p (g i), ∑ b, c b • center u p b⟫ := by
  rw [← sub_eq_zero, ← inner_sub_left, inner_sum]
  simp [real_inner_smul_right, h]

theorem combine (u : I → V) (p : A → I → ℝ) (t : A → ℝ) :
    (∑ i, (∑ a, t a * p a i) • u i) = ∑ a, t a • center u p a := by
  simp_rw [Finset.sum_smul, mul_smul, center, Finset.smul_sum]
  exact Finset.sum_comm

theorem variance {w x : I → ℝ} {b : ℝ} (hw : ∀ i, 0 ≤ w i)
    (h₀ : ∑ i, w i = 1) (h₁ : ∑ i, w i * x i = b)
    (h₂ : ∑ i, w i * x i ^ 2 = b ^ 2) (i : I) (hi : w i ≠ 0) :
    x i = b := by
  have h : ∑ j, w j * (x j - b) ^ 2 = 0 := by
    calc
      _ = ∑ j, (w j * x j ^ 2 - 2 * b * (w j * x j) + b ^ 2 * w j) := by
        apply Finset.sum_congr rfl
        intros
        ring
      _ = 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, h₀, h₁, h₂]
        ring
  have h' := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hw j) (sq_nonneg (x j - b)))).mp h i (Finset.mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h').resolve_left hi))

theorem stress [DecidableEq A] (C : I → A → ℝ)
    (h : ∀ a b, ∑ i, C i a * C i b = if a = b then (1 : ℝ) else 0)
    (T : A → A → ℝ) :
    (∑ a, ∑ b, (∑ i, C i a * C i b) * T a b) = ∑ a, T a a := by
  simp [h, ite_mul]

end RotationChargeGroups
