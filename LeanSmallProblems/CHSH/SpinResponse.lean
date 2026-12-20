module

public import LeanSmallProblems.CHSH.SpinBell

/-! # Realizing all active and scalar responses to one common state -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Spin

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma params {p : ℝ} (hu : p ≤ 1) :
    ∃ a b : ℝ, 2 * a * b = 1 ∧ a ^ 2 + b ^ 2 * p = 1 := by
  let q := √(1-p)
  let a := √((1+q)/2)
  have hq : q ^ 2 = 1-p := Real.sq_sqrt (by linarith)
  have h : 0 < (1+q)/2 := by unfold q; positivity
  have ha : a ^ 2 = (1+q)/2 := Real.sq_sqrt h.le
  have pa : 0 < a := Real.sqrt_pos.mpr h
  refine ⟨a, (2 * a)⁻¹, mul_inv_cancel₀ (by positivity), ?_⟩
  rw [inv_pow, inv_mul_eq_div, mul_pow, ha]
  have pq : 0 < 1 + q := by linarith
  field_simp
  nlinarith only [hq]

namespace Bell
variable (s : Bell E H)

def state (r : E) (a b : ℝ) : H := a • s.w + b • s.A r s.w

lemma gram (x y : E) : ⟪s.A x s.w, s.A y s.w⟫ = ⟪x, y⟫ :=
  (s.ha.data.diag s.w x y).trans (by rw [s.unit, mul_one])

lemma norm_state (r : E) {a b : ℝ} (h : a ^ 2 + b ^ 2 * ⟪r, r⟫ = 1) :
    ⟪s.state r a b, s.state r a b⟫ = 1 := by
  simp only [state, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    s.unit, real_inner_comm (s.A r s.w) s.w, s.mean, s.gram]
  linarith

lemma scalar_value (r n : E) {a b : ℝ} (h : 2 * a * b = 1) :
    ⟪s.A n (s.state r a b), s.state r a b⟫ = ⟪n, r⟫ := by
  have e : ⟪s.A n (s.A r s.w), s.A r s.w⟫ = 0 := by
    have g := s.ha.exchange (s.A r s.w) s.w n r
    have sq : s.A r (s.A r s.w) = ⟪r, r⟫ • s.w := by
      have q := s.ha.anti r r s.w
      rw [mul_smul, ← two_smul ℝ] at q
      exact smul_right_injective H (by norm_num : (2:ℝ) ≠ 0) q
    rw [sq, real_inner_smul_left, real_inner_comm (s.A n s.w), s.mean, s.mean] at g
    linarith
  have f := s.ha.sym n (s.A r s.w) s.w
  simp only [state, map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, e, f, s.mean, s.gram, real_inner_comm n r]
  linarith only [congrArg (fun c => c * ⟪n, r⟫) h]

def corr (r n : E) (a b : ℝ) := (a ^ 2 - b ^ 2 * ⟪r, r⟫) • n + (2 * b ^ 2 * ⟪n, r⟫) • r

lemma active_value (r n v : E) (a b : ℝ) :
    ⟪s.A n (s.state r a b), s.C v (s.state r a b)⟫ = ⟪corr r n a b, v⟫ := by
  have h := s.ha.exchange (s.A r s.w) (s.A v s.w) n r
  have sq : ∀ w, s.A r (s.A r w) = ⟪r, r⟫ • w := by
    intro w
    have q := s.ha.anti r r w
    rw [mul_smul, ← two_smul ℝ] at q
    exact smul_right_injective H (by norm_num : (2:ℝ) ≠ 0) q
  rw [sq, real_inner_smul_left, ← s.ha.sym n s.w, s.gram, s.gram] at h
  have g := s.ha.exchange s.w (s.A v s.w) n r
  rw [← s.ha.sym n (s.A r s.w), real_inner_comm (s.A v s.w) s.w, s.mean] at g
  simp only [state, map_add, map_smul, ← s.ac r v s.w, s.same, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, s.gram, corr]
  linarith only [congrArg (fun c => b ^ 2 * c) h, congrArg (fun c => a * b * c) g]

lemma corr_norm (r n : E) (unit : ⟪n, n⟫ = 1) {a b : ℝ} (h : 2 * a * b = 1)
    (e : a ^ 2 + b ^ 2 * ⟪r, r⟫ = 1) :
    ⟪corr r n a b, corr r n a b⟫ = 1 - ‖r‖ ^ 2 + ⟪n, r⟫ ^ 2 := by
  simp only [corr, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, unit, real_inner_comm n r, ← real_inner_self_eq_norm_sq]
  linarith only [congrArg (fun c : ℝ => c ^ 2) e,
    congrArg (fun c : ℝ => c ^ 2 * (⟪n, r⟫ ^ 2 - ⟪r, r⟫)) h]

end Bell

lemma respond (x : E) {t : ℝ} (h : t ^ 2 ≤ ⟪x, x⟫) :
    ∃ y, ⟪y, y⟫ ≤ 1 ∧ ⟪x, y⟫ = t := by
  by_cases g : ⟪x, x⟫ = 0
  · refine ⟨0, by simp, ?_⟩
    rw [inner_zero_right]
    nlinarith
  have p := lt_of_le_of_ne real_inner_self_nonneg (Ne.symm g)
  refine ⟨(t / ⟪x, x⟫) • x, ?_, by rw [real_inner_smul_right, div_mul_cancel₀ _ g]⟩
  rw [real_inner_smul_right, real_inner_smul_left, div_mul_cancel₀ _ g,
    div_mul_eq_mul_div, div_le_iff₀ p, one_mul, ← sq]
  exact h

lemma cliff_obs {C : E →ₗ[ℝ] Op H} (hc : Rank.Clifford C) {v : E} (h : ⟪v, v⟫ ≤ 1) :
    Observable (C v) := by
  refine ⟨hc.sym v, fun x => ?_⟩
  rw [hc.data.diag x v v]
  exact mul_le_of_le_one_left real_inner_self_nonneg h

end CHSH.Quantum.Spin
