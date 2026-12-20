module

public import LeanSmallProblems.CHSH.Shared

/-! # Positive affine Clifford operators and an explicit invertible filter -/
@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Shared
open Spin

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] (s : Bell E H)

def lin (p b : ℝ) (v : E) : Op H := p • LinearMap.id + b • s.C v

lemma act (p b : ℝ) (v : E) (z : H) : lin s p b v z = p • z + b • s.C v z := rfl

lemma sym (p b : ℝ) (v : E) (u z : H) :
    ⟪u, lin s p b v z⟫ = ⟪lin s p b v u, z⟫ := by
  simp only [act, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    s.hc.sym v u z]

lemma commute (p b : ℝ) (v x : E) (z : H) :
    lin s p b v (s.A x z) = s.A x (lin s p b v z) := by
  rw [act, act, map_add, map_smul, map_smul, s.ac x v z]

lemma square (r : E) (z : H) : s.C r (s.C r z) = ⟪r, r⟫ • z := by
  have h := s.hc.anti r r z
  rw [mul_smul, ← two_smul ℝ] at h
  exact smul_right_injective H (by norm_num : (2 : ℝ) ≠ 0) h

lemma positive {p : ℝ} {v : E} (hv : ‖v‖ ≤ p) (z : H) :
    0 ≤ ⟪z, lin s p 1 v z⟫ := by
  have he : ‖s.C v z‖ = ‖v‖ * ‖z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, ← real_inner_self_eq_norm_sq, s.hc.data.diag,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have h := (abs_le.mp (abs_real_inner_le_norm z (s.C v z))).1
  rw [he] at h
  rw [act, one_smul, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  nlinarith only [h,mul_le_mul_of_nonneg_right hv (sq_nonneg ‖z‖)]

lemma mass_value (p : ℝ) (v : E) : ⟪s.w, lin s p 1 v s.w⟫ = p := by
  rw [act, one_smul, inner_add_right, real_inner_smul_right, s.unit, s.same,
    real_inner_comm, s.mean]
  ring

lemma spin_value (p : ℝ) (v x : E) :
    ⟪s.A x s.w, lin s p 1 v s.w⟫ = ⟪x, v⟫ := by
  rw [act, one_smul, inner_add_right, real_inner_smul_right, s.mean, s.same, s.gram]
  ring

lemma root {r : E} {a b : ℝ} (h : 2 * a * b = 1) (e : a ^ 2 + b ^ 2 * ⟪r, r⟫ = 1)
    (z : H) : lin s a b r (lin s a b r z) = lin s 1 1 r z := by
  simp only [act, map_add, map_smul, square]
  linear_combination (norm := module) e • z + h • (s.C r z)

lemma inverse {r : E} {a b : ℝ} (h : 2 * a * b = 1) (e : a ^ 2 + b ^ 2 * ⟪r, r⟫ = 1)
    (hr : ⟪r, r⟫ < 1) :
    ∃ c d : ℝ, (∀ z, lin s c d r (lin s a b r z) = z) ∧
      ∀ z, lin s a b r (lin s c d r z) = z := by
  let t := a ^ 2 - b ^ 2 * ⟪r, r⟫
  have hn : t ≠ 0 := by
    have sq : t^2 = 1-⟪r, r⟫ := by
      unfold t
      linear_combination (a ^ 2 + b ^ 2 * ⟪r, r⟫ + 1)*e - (2 * a * b+1)*⟪r, r⟫*h
    intro g
    rw [g] at sq
    linarith
  have q : a * (a/t) + b * (-b/t) * ⟪r, r⟫ = 1 := by
    field_simp
    unfold t
    ring
  have p : a * (-b/t) + b * (a/t) = 0 := by ring
  refine ⟨a/t,-b/t, ?_, ?_⟩ <;> intro z <;> simp only [act, map_add, map_smul, square] <;>
    linear_combination (norm := module) q • z + p • (s.C r z)

end CHSH.Quantum.Shared
