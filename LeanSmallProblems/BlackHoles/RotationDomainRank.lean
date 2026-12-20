module
public import LeanSmallProblems.BlackHoles.RotationSplitBalance

/-! # Many independent charge pairs, and a certificate against rank two -/
@[expose] public section
noncomputable section
namespace RotationDomainRank
open scoped RealInnerProductSpace

variable {ι J L : Type*} [Fintype ι]
open RotationSplitBalance

theorem channels (a : J → ι → ℝ) (w : L → ι → ℝ) (hw : ∀ k i, 0 ≤ w k i) :
    (∃ q p : L → ι → ℝ, ∀ k, (∀ i, q k i ^ 2 + p k i ^ 2 = w k i) ∧
       ∀ j, moment (a j) (re (q k) (p k)) = 0 ∧ moment (a j) (im (q k) (p k)) = 0) ↔
    (∃ x y : L → ι → ℝ, ∀ k, (∀ i, x k i ^ 2 + y k i ^ 2 = w k i ^ 2) ∧
       ∀ j, moment (a j) (x k) = 0 ∧ moment (a j) (y k) = 0) := by
  constructor
  · rintro ⟨q,p,h⟩
    choose x y hy using fun k => (realize a (w k) (hw k)).mp ⟨q k,p k,h k⟩
    exact ⟨x,y,hy⟩
  · rintro ⟨x,y,h⟩
    choose q p hp using fun k => (realize a (w k) (hw k)).mpr ⟨x k,y k,h k⟩
    exact ⟨q,p,hp⟩

theorem angle {x y z t : ℝ} (h₁ : x ^ 2 + y ^ 2 = 1)
    (h₂ : z ^ 2 + t ^ 2 = 1) (h : (x + z) ^ 2 + (y + t) ^ 2 = 2) : x * z + y * t = 0 := by
  linarith

theorem lagrange (a b c d : ℝ) :
    (a * d - b * c) ^ 2 + (a * c + b * d) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by ring

theorem obstruction {a b c d x y : ℝ} (h₁ : a ^ 2 + b ^ 2 = 1) (h₂ : c ^ 2 + d ^ 2 = 1)
    (h₃ : x ^ 2 + y ^ 2 = 1)
    (h₄ : (a + c) ^ 2 + (b + d) ^ 2 = 2) (h₅ : (a + x) ^ 2 + (b + y) ^ 2 = 2)
    (h₆ : (c + x) ^ 2 + (d + y) ^ 2 = 2) : False := by
  have h := lagrange a b c d
  rw [h₁,h₂,angle h₁ h₂ h₄] at h
  have hn : a * d - b * c ≠ 0 := by intro e; rw [e] at h; norm_num at h
  have hx : x = 0 := by
    apply (mul_eq_zero.mp (show (a * d - b * c) * x = 0 by
      linear_combination d * angle h₁ h₃ h₅ - b * angle h₂ h₃ h₆)).resolve_left hn
  have hy : y = 0 := by
    apply (mul_eq_zero.mp (show (a * d - b * c) * y = 0 by
      linear_combination a * angle h₂ h₃ h₆ - c * angle h₁ h₃ h₅)).resolve_left hn
  norm_num [hx,hy] at h₃

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gram_norm (a : ι → ℝ) (v : ι → E) :
    (∑ i, ∑ j, a i * a j * ⟪v i,v j⟫) = ‖∑ i, a i • v i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

theorem gram_iff (a : ι → ℝ) (v : ι → E) :
    (∑ i, ∑ j, a i * a j * ⟪v i,v j⟫) = 0 ↔ ∑ i, a i • v i = 0 := by
  rw [gram_norm]
  simp

theorem polarize {x y : E} (hx : ‖x‖ ^ 2 = 1) (hy : ‖y‖ ^ 2 = 1)
    (h : ‖x + y‖ ^ 2 = 2) : ⟪x,y⟫ = 0 := by
  simp_rw [← real_inner_self_eq_norm_sq] at hx hy h
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm y x] at h
  linarith [real_inner_comm x y]

end RotationDomainRank
