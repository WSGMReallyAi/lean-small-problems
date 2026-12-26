module
public import LeanSmallProblems.CHSH.SharedSignWalk

/-! # Moving a commuting binary test to the partner without a spectral theorem -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.SignQuantum

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Motion

variable (A : Motion H)

def residual (c r : ℝ) (x : H) := c • A.f x - r • x

theorem spread (w x : H) :
    ‖A.pos w - A.pos x‖ ^ 2 + ‖A.neg w + A.neg x‖ ^ 2 + 2 * ‖A.g w‖ ^ 2 ≤
      4 * (‖w - A.f x‖ ^ 2 + ‖x‖ ^ 2) := by
  rw [norm_sub_sq_real, norm_add_sq_real, norm_sub_sq_real]
  linarith only [A.total_sq w, A.total_sq x, A.bias w x, sq_nonneg ‖A.g x‖, sq_nonneg ‖A.f x‖]

theorem variance (c r : ℝ) (x : H) :
    ‖A.residual (c + 1) (r + 1) (A.pos x)‖ ^ 2 +
    ‖A.residual (c + 1) (r - 1) (A.neg x)‖ ^ 2 +
    2 * ‖A.residual (c + 1) (-r) (A.g x)‖ ^ 2 ≤
      4 * (‖A.residual c r x‖ ^ 2 + ‖x‖ ^ 2) := by
  let w := A.residual (c + 1) r x
  have h₁ : A.residual (c + 1) (r + 1) (A.pos x) = A.pos w - A.pos x := by
    simp only [w, residual, map_sub, map_add, map_smul, A.pos_f, add_smul, one_smul]
    abel
  have h₂ : A.residual (c + 1) (r - 1) (A.neg x) = A.neg w + A.neg x := by
    simp only [w, residual, map_sub, map_smul, A.neg_f, sub_smul, one_smul]
    abel
  have h₃ : A.residual (c + 1) (-r) (A.g x) = -A.g w := by
    simp only [w, residual, map_sub, map_smul, A.anti, neg_smul, smul_neg]
    abel
  have h₄ : A.residual c r x = w - A.f x := by
    simp only [w, residual, add_smul, one_smul]
    abel
  rw [h₁, h₂, h₃, norm_neg, h₄]
  exact A.spread w x

theorem terminal (h c r : ℝ) (hh : 0 ≤ h) (x y : H) (hy : ‖y‖ ≤ ‖x‖) :
    h * c * (⟪y, A.f x⟫ - ⟪A.walk 0 r x, A.f x⟫) ≤
      h ^ 2 * ‖x‖ ^ 2 + ‖A.residual c r x‖ ^ 2 := by
  have hm := (abs_real_inner_le_norm y x).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg x))
  have hr : r * ⟪y - A.walk 0 r x, x⟫ ≤ 0 := by
    rw [inner_sub_left, walk]
    split
    · simp only [LinearMap.id_apply, real_inner_self_eq_norm_sq]
      exact mul_nonpos_of_nonneg_of_nonpos (by assumption)
        (by linarith only [(abs_le.mp hm).2])
    · simp only [LinearMap.neg_apply, LinearMap.id_apply, inner_neg_left,
        real_inner_self_eq_norm_sq]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (by linarith only [(abs_le.mp hm).1])
  have hd : ‖y - A.walk 0 r x‖ ≤ 2 * ‖x‖ := by
    have hw := le_of_sq_le_sq (A.walk_bound 0 r x) (norm_nonneg x)
    exact (norm_sub_le _ _).trans (by linarith)
  have hw := (le_abs_self _).trans ((abs_real_inner_le_norm (y - A.walk 0 r x)
    (A.residual c r x)).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _)))
  have hw' := mul_le_mul_of_nonneg_left hw hh
  have hq : ⟪y - A.walk 0 r x, A.residual c r x⟫ =
      c * (⟪y, A.f x⟫ - ⟪A.walk 0 r x, A.f x⟫) - r * ⟪y - A.walk 0 r x, x⟫ := by
    rw [residual, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      inner_sub_left]
  rw [hq] at hw'
  linarith only [hw', mul_nonpos_of_nonneg_of_nonpos hh hr,
    sq_nonneg (h * ‖x‖ - ‖A.residual c r x‖)]

theorem score_step {T : H →ₗ[ℝ] H} (ht : A.Respects T) (n : ℕ) (r : ℝ) (x : H) :
    4 * (⟪T x, A.f x⟫ - ⟪A.walk (n + 1) r x, A.f x⟫) =
    (⟪T (A.pos x), A.f (A.pos x)⟫ - ⟪A.walk n (r + 1) (A.pos x), A.f (A.pos x)⟫) +
    (⟪T (A.neg x), A.f (A.neg x)⟫ - ⟪A.walk n (r - 1) (A.neg x), A.f (A.neg x)⟫) +
    2 * (⟪(-T) (A.g x), A.f (A.g x)⟫ - ⟪A.walk n (-r) (A.g x), A.f (A.g x)⟫) := by
  have hi := A.total (T x) (A.f x)
  have hk := A.kernel n r x (A.f x)
  rw [A.pos_f, A.neg_f, A.anti, inner_neg_right] at hk
  rw [A.pos_f, A.neg_f, A.anti, inner_neg_right, ← ht.plus, ← ht.minus, ← ht.2] at hi
  rw [LinearMap.neg_apply, inner_neg_left]
  linarith only [hi, hk]

theorem approximation (h : ℝ) (hh : 0 ≤ h) (n : ℕ) (c r : ℝ) (x : H)
    (T : H →ₗ[ℝ] H) (ht : A.Respects T) (hc : ∀ z, ‖T z‖ ≤ ‖z‖) :
    h * (c + n) * (⟪T x, A.f x⟫ - ⟪A.walk n r x, A.f x⟫) ≤
      (h ^ 2 + n) * ‖x‖ ^ 2 + ‖A.residual c r x‖ ^ 2 := by
  induction n generalizing c r x T with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    exact A.terminal h c r hh x (T x) (hc x)
  | succ n ih =>
    have hm : ∀ z, ‖(-T) z‖ ≤ ‖z‖ := by
      intro z
      rw [LinearMap.neg_apply, norm_neg]
      exact hc z
    have hp := ih (c + 1) (r + 1) (A.pos x) T ht hc
    have hq := ih (c + 1) (r - 1) (A.neg x) T ht hc
    have hg := ih (c + 1) (-r) (A.g x) (-T) ht.flip hm
    rw [Nat.cast_succ]
    linarith only [hp, hq, hg, A.variance c r x,
      congrArg (fun a : ℝ => (h ^ 2 + n) * a) (A.total_sq x),
      congrArg (fun a : ℝ => h * (c + 1 + n) * a) (A.score_step ht n r x)]

end Motion

namespace Motion
variable (A : Motion H)

/-- Explicit finite degree sufficient for a prescribed additive error. -/
theorem walk_error (x : H) (hx : ‖x‖ ^ 2 = 1) (T : H →ₗ[ℝ] H) (ht : A.Respects T)
    (hc : ∀ z, ‖T z‖ ≤ ‖z‖) {ε : ℝ} (he : 0 < ε) (n : ℕ) (hn : (2 / ε) ^ 2 < n) :
    ⟪T x, A.f x⟫ ≤ ⟪A.walk n 0 x, A.f x⟫ + ε := by
  have h : 0 < (2 : ℝ) / ε := by positivity
  have hq : 0 < (n:ℝ) := lt_of_le_of_lt (sq_nonneg _) hn
  have ha := A.approximation (2 / ε) h.le n 0 0 x T ht hc
  simp only [zero_add, hx, mul_one, residual, zero_smul, sub_zero, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at ha
  apply le_of_mul_le_mul_left _ (mul_pos h hq)
  have hi : 2 / ε * (n:ℝ) * ε = 2 * n := by field_simp
  linarith only [ha, hn, hi]

theorem transfer (x : H) (hx : ‖x‖ ^ 2 = 1) (T : H →ₗ[ℝ] H) (ht : A.Respects T)
    (hc : ∀ z, ‖T z‖ ≤ ‖z‖) {u : ℝ} (hu : ∀ n, ⟪A.walk n 0 x, A.f x⟫ ≤ u) :
    ⟪T x, A.f x⟫ ≤ u := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 / ε) ^ 2)
  exact (A.walk_error x hx T ht hc he n hn).trans (add_le_add_left (hu n) _)

end Motion

end CHSH.Quantum.Shared.SignQuantum
