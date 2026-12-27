module
public import LeanSmallProblems.CHSH.TripGaps

/-! # Two operator residuals at each question and a diagonal comparison -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.W

open scoped RealInnerProductSpace
open CHSH.Quantum
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype I]
  {μ : I → ℝ} {n : I → Vec} (G : Game H n)

namespace Game

theorem left_res (L : Law μ n) (t : ℝ) (w ξ : H) (i : I) :
    ‖G.B i ξ - (t + 1) • G.A i w + G.plus w i‖ ≤
      ‖G.both w i‖ + G.rGap t w ξ i := by
  let e := G.B i (G.vecGap t w ξ i) + t • (w - G.B i (G.B i w))
  have he : ‖e‖ ≤ G.rGap t w ξ i := by
    apply le_of_sq_le_sq _ (G.rGap_pos _ _ _ _)
    rw [← real_inner_self_eq_norm_sq, rGap_sq]
    exact le_trans (gap_row (G.pair i i).hb _ _ _)
      (le_add_of_nonneg_right (sub_nonneg.mpr ((G.pair i i).hc.bound _)))
  have eq : G.B i ξ - (t + 1) • G.A i w + G.plus w i =
      -G.A i (G.both w i + e) := by
    simp only [both, e, vecGap, map_add, map_sub, map_smul, ← (G.pair i i).ab ξ, G.ref_sq L]
    module
  rw [eq, norm_neg, G.ref_norm L]
  exact (norm_add_le _ _).trans (by gcongr)

theorem right_res (L : Law μ n) {t : ℝ} (ht : 0 < t) (w ξ : H) (i : I) :
    ‖G.C i ξ - t • G.plus w i + (t + 1) • G.A i w‖ ≤
      t*‖G.both w i‖ + G.rGap t w ξ i := by
  let e := G.C i (G.vecGap t w ξ i) + ( - 1:ℝ) • (w - G.C i (G.C i w))
  have he : ‖e‖ ≤ G.rGap t w ξ i := by
    apply le_of_sq_le_sq _ (G.rGap_pos _ _ _ _)
    rw [← real_inner_self_eq_norm_sq, rGap_sq]
    have h := gap_row (G.pair i i).hc (G.vecGap t w ξ i) w ( - 1)
    dsimp only [e]
    linarith only [h, mul_le_mul_of_nonneg_left ((G.pair i i).hb.bound w) (sq_nonneg t)]
  have eq : G.C i ξ - t • G.plus w i + (t + 1) • G.A i w =
      G.A i (t • G.both w i - e) := by
    simp only [both, e, vecGap, map_add, map_sub, map_smul, ← (G.pair i i).ac ξ,
      (G.pair i i).bc w, G.ref_sq L]
    module
  rw [eq, G.ref_norm L]
  apply (norm_sub_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  gcongr

omit [Fintype I] in
theorem mix_le (w : H) (hw : ⟪w, w⟫ = 1) (i : I) :
    |G.mix w i i| ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs, one_pow, mix, sq]
  exact le_trans (real_inner_mul_inner_self_le _ _) (le_trans
    (mul_le_of_le_one_right real_inner_self_nonneg (((G.pair i i).hc.bound w).trans_eq hw))
    (((G.pair i i).hb.bound w).trans_eq hw))

theorem diag (L : Law μ n) {t : ℝ} (ht : 0 < t) {w ξ : H}
    (hw : ⟪w, w⟫ = 1) (hξ : ‖ξ‖ ≤ t + 1) (i : I) :
    |G.mix w i i - (t ^ 2 + 1 - ⟪ξ, ξ⟫) / (2 * t)| ≤ (t + 1) / t * G.rGap t w ξ i := by
  let x := t • G.B i w - G.C i w
  let a := Real.sqrt (t ^ 2 + 1 - 2 * t * G.mix w i i)
  obtain ⟨h₀, h₁⟩ := abs_le.mp (G.mix_le w hw i)
  have f : ‖x‖^2 ≤ t ^ 2 + 1 - 2 * t * G.mix w i i := by
    rw [← real_inner_self_eq_norm_sq, mix]
    simp only [x, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (G.B i w) (G.C i w)]
    linarith only [mul_le_mul_of_nonneg_left (((G.pair i i).hb.bound w).trans_eq hw)
      (sq_nonneg t), ((G.pair i i).hc.bound w).trans_eq hw]
  have e : a ^ 2 = t ^ 2 + 1 - 2 * t * G.mix w i i :=
    Real.sq_sqrt (le_trans (sq_nonneg _) f)
  have ha : ‖x‖ ≤ a := le_of_sq_le_sq (f.trans_eq e.symm) (Real.sqrt_nonneg _)
  have au : a ≤ t + 1 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [e]
    nlinarith only [mul_le_mul_of_nonneg_left h₀ ht.le]
  have ad : |a-‖ξ‖| ≤ G.rGap t w ξ i := by
    apply le_of_sq_le_sq _ (G.rGap_pos _ _ _ _)
    have h := (real_inner_le_norm x (G.A i ξ)).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
    rw [G.ref_norm L] at h
    rw [sq_abs, G.rGap_expand L, hw, real_inner_self_eq_norm_sq]
    dsimp only [x] at h
    linarith only [e, h]
  have sq : |a ^ 2-‖ξ‖^2| ≤ 2 * (t + 1) * G.rGap t w ξ i := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (show 0 ≤ a+‖ξ‖ by
      linarith [norm_nonneg ξ, norm_nonneg x])]
    exact mul_le_mul (by linarith only [au, hξ]) ad (abs_nonneg _) (by positivity)
  have eq : G.mix w i i - (t ^ 2 + 1 - ⟪ξ, ξ⟫) / (2 * t) = -(a ^ 2-‖ξ‖^2) / (2 * t) := by
    rw [e, real_inner_self_eq_norm_sq]
    field_simp
    ring
  rw [eq, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * t), div_le_iff₀ (by positivity)]
  convert sq using 1
  field_simp

end Game

end CHSH.Trip.W
