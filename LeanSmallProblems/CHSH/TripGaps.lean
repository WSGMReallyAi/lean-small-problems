module
public import LeanSmallProblems.CHSH.TripClassification

/-! # Accounting directly for nonprojective binary decisions -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.W

open scoped RealInnerProductSpace
open CHSH.Quantum
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype I]
  {μ : I → ℝ} {n : I → Vec} (G : Game H n)

/-- The coefficient of an error which is lost upon applying a contraction
is bounded by the same slack as in its own squared norm. -/
theorem gap_row {T : Op H} (h : Observable T) (d w : H) (r : ℝ) :
    let x := T d + r • (w - T (T w))
    ⟪x, x⟫ ≤ ⟪d, d⟫ + r ^ 2 * (⟪w, w⟫ - ⟪T w, T w⟫) := by
  have e := h.bound (d - r • T w)
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm d (T w), real_inner_comm (T d) (T (T w)),
    real_inner_comm (T d) w, real_inner_comm w (T (T w)), h.symm d w, ← h.symm w (T w)]
    at e ⊢
  linarith only [e]

theorem combined_error {U V : Op H} (h : Observable U) (k : Observable V)
    (e : Function.Commute U V) (w : H) :
    let x := U (V w) - (U w + V w) + w
    ⟪x, x⟫ ≤ 4 * (⟪w, w⟫ - ⟪w, U w⟫ - ⟪w, V w⟫ + ⟪U w, V w⟫) := by
  have comm : Function.Commute (error U) V := by
    intro x
    rw [error_apply, error_apply, map_smul, map_sub, e x]
  have step := (error_effect h).decrease k comm w
  have hd : ⟪error V w, error U (error V w)⟫ ≤ ⟪error U w, error V w⟫ := by
    rw [error_apply (U := V), real_inner_smul_left, map_smul, real_inner_smul_right,
      real_inner_smul_right, map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_sub_right]
    rw [real_inner_comm (error U w) (V w), ← (error_effect h).symm w (V w),
      (error_effect h).symm w w]
    linarith only [step]
  have b := le_trans ((error_effect h).square (error V w)) hd
  have eq : error U (error V w) =
      (1 / 4:ℝ) • (U (V w) - (U w + V w) + w) := by
    rw [error_apply, error_apply, map_smul, map_sub]
    module
  rw [eq, real_inner_smul_left, real_inner_smul_right, error_pair, error_value, error_value] at b
  linarith only [b]


theorem Game.ref_sq (L : Law μ n) (i : I) (v : H) : G.A i (G.A i v) = v := by
  have h := (G.pair i i).spin v
  rw [L.unit i, mul_one, ← two_smul ℝ] at h
  apply (smul_right_injective H (by norm_num : (2:ℝ) ≠ 0))
  exact h

theorem Game.ref_iso (L : Law μ n) (i : I) (v w : H) :
    ⟪G.A i v, G.A i w⟫ = ⟪v, w⟫ := by
  rw [(G.pair i i).ha.symm, G.ref_sq L i]

theorem Game.ref_norm (L : Law μ n) (i : I) (v : H) : ‖G.A i v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, G.ref_iso L]

namespace Game

def plus (w : H) (i : I) := G.B i w + G.C i w
def both (w : H) (i : I) := G.B i (G.C i w) - G.A i (G.plus w i) + w
def mix (w : H) (i j : I) := ⟪G.B i w, G.C j w⟫
def left (w : H) (i : I) := ⟪w, G.A i (G.B i w)⟫
def right (w : H) (i : I) := ⟪w, G.A i (G.C i w)⟫
def vecGap (t : ℝ) (w ξ : H) (i : I) := t • G.B i w - G.C i w - G.A i ξ

def rGap (t : ℝ) (w ξ : H) (i : I) :=
  Real.sqrt (⟪G.vecGap t w ξ i, G.vecGap t w ξ i⟫ +
    t ^ 2 * (⟪w, w⟫ - ⟪G.B i w, G.B i w⟫) +
    (⟪w, w⟫ - ⟪G.C i w, G.C i w⟫))

theorem both_bound (L : Law μ n) (w : H) (i : I) :
    ‖G.both w i‖ ^ 2 ≤ 4 * (⟪w, w⟫ - G.left w i - G.right w i + G.mix w i i) := by
  let h := G.pair i i
  have comm : Function.Commute ((G.A i).comp (G.B i)) ((G.A i).comp (G.C i)) := by
    intro x
    simp only [LinearMap.comp_apply]
    rw [← h.ab (G.C i x), ← h.ac (G.B i x), h.bc x]
  have b := combined_error (Tight.product h.ha h.hb h.ab)
    (Tight.product h.ha h.hc h.ac) comm w
  simp only [LinearMap.comp_apply, ← h.ab (G.C i w), G.ref_sq L, G.ref_iso L] at b
  simp only [← real_inner_self_eq_norm_sq, both, plus, map_add, left, right, mix]
  exact b

omit [Fintype I] in
theorem rGap_pos (t : ℝ) (w ξ : H) (i : I) : 0 ≤ G.rGap t w ξ i :=
  Real.sqrt_nonneg _

omit [Fintype I] in
theorem rGap_sq (t : ℝ) (w ξ : H) (i : I) :
    G.rGap t w ξ i ^ 2 = ⟪G.vecGap t w ξ i, G.vecGap t w ξ i⟫ +
      t ^ 2 * (⟪w, w⟫ - ⟪G.B i w, G.B i w⟫) +
      (⟪w, w⟫ - ⟪G.C i w, G.C i w⟫) :=
  Real.sq_sqrt (add_nonneg (add_nonneg real_inner_self_nonneg
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ((G.pair i i).hb.bound _))))
    (sub_nonneg.mpr ((G.pair i i).hc.bound _)))

omit [Fintype I] in
theorem vecGap_bound (t : ℝ) (w ξ : H) (i : I) :
    ‖G.vecGap t w ξ i‖ ≤ G.rGap t w ξ i := by
  apply le_of_sq_le_sq _ (G.rGap_pos _ _ _ _)
  rw [← real_inner_self_eq_norm_sq, rGap_sq]
  linarith only [mul_le_mul_of_nonneg_left ((G.pair i i).hb.bound w) (sq_nonneg t),
    (G.pair i i).hc.bound w]

theorem rGap_expand (L : Law μ n) (t : ℝ) (w ξ : H) (i : I) :
    G.rGap t w ξ i ^ 2 = (t ^ 2 + 1) * ⟪w, w⟫ - 2 * t * G.mix w i i + ⟪ξ, ξ⟫ -
      2 * ⟪t • G.B i w - G.C i w, G.A i ξ⟫ := by
  rw [rGap_sq, vecGap, mix]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    G.ref_iso L, real_inner_comm (G.B i w) (G.C i w), real_inner_comm (G.B i w) (G.A i ξ),
    real_inner_comm (G.C i w) (G.A i ξ)]
  ring

end Game

end CHSH.Trip.W
