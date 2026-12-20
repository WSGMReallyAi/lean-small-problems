module
public import LeanSmallProblems.BlackHoles.RotationDomainRank

/-! # Electric and dual magnetic copies on a running-scalar seed -/
@[expose] public section
noncomputable section
namespace RotationDomainDual
open scoped RealInnerProductSpace

theorem inverse {w : ℝ} (hw : 0 < w) (x y : ℝ) :
    w⁻¹ * ((w * x) ^ 2 + (w * y) ^ 2) = w * (x ^ 2 + y ^ 2) ∧
    w⁻¹ * ((w * x) ^ 2 - (w * y) ^ 2) = -(w * (y ^ 2 - x ^ 2)) := by
  constructor <;> field_simp
  ring

theorem source {w : ℝ} (hw : 0 < w) (d z : ℝ) :
    (-d / w ^ 2) * (-w ^ 2 * z) = d * z := by
  field_simp

theorem orthogonal {r w : ℝ} (hw : 0 < w) (hn : w ≠ 1)
    (h : w * r = w⁻¹ * r) : r = 0 := by
  have hg : w * r - w⁻¹ * r = 0 := sub_eq_zero.mpr h
  rw [← sub_mul] at hg
  apply (mul_eq_zero.mp hg).resolve_left
  intro he
  have hu := sub_eq_zero.mp he
  have hb : w ^ 2 = 1 := by
    calc
      w ^ 2 = w * w := by ring
      _ = w * w⁻¹ := by rw [← hu]
      _ = 1 := mul_inv_cancel₀ hw.ne'
  rcases lt_or_gt_of_ne hn with h | h <;> nlinarith

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

theorem signed (p ε : ι → ℝ) (a : ι → E) :
    ∑ i, (p i * ε i) • a i = ∑ i, p i • (ε i • a i) := by
  exact Finset.sum_congr rfl (fun i _ => mul_smul _ _ _)

theorem mean (p : ι → ℝ) (a : ι → E) (v : E)
    (hp : ∑ i, p i = 1) (h : ∀ i, ⟪a i, v⟫ = ‖v‖ ^ 2)
    (hn : ‖∑ i, p i • a i‖ ^ 2 = ‖v‖ ^ 2) : ∑ i, p i • a i = v := by
  have he : ⟪∑ i, p i • a i, v⟫ = ‖v‖ ^ 2 := by
    rw [sum_inner]
    simp_rw [real_inner_smul_left, h]
    rw [← Finset.sum_mul, hp, one_mul]
  apply sub_eq_zero.mp
  rw [← norm_eq_zero]
  have g : ‖∑ i, p i • a i - v‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hn, he]
    ring
  simpa using g

theorem rank_test (a : ι → E) (p : ι → ℝ) (k : ℝ)
    (hp : ∑ i, p i = 1)
    (h : ∀ i, ∑ j, p j * ⟪a i, a j⟫ = k) :
    ‖∑ j, p j • a j‖ ^ 2 = k ∧ ∀ i, ⟪a i, ∑ j, p j • a j⟫ = k := by
  have he (i : ι) : ⟪a i, ∑ j, p j • a j⟫ = k := by
    rw [inner_sum]
    simp_rw [real_inner_smul_right]
    exact h i
  refine ⟨?_, he⟩
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [real_inner_smul_left, he]
  rw [← Finset.sum_mul, hp, one_mul]

end RotationDomainDual
