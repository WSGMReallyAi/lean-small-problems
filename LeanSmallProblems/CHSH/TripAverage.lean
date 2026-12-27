module
public import LeanSmallProblems.CHSH.TripEnergy

/-! # Keeping the two residuals when passing to receiver averages -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.W

open scoped RealInnerProductSpace
open CHSH.Quantum
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype I]
  {μ : I → ℝ} {n : I → Vec} (G : Game H n)

def wt (μ : I → ℝ) (i : I) := 3 * μ i

theorem weights (L : Law μ n) : Weights (wt μ) :=
  ⟨fun i => mul_nonneg (by norm_num) (L.pos i),
   by unfold wt; rw [← mul_sum, L.total, mul_one]⟩

namespace Game

def M (μ : I → ℝ) := errors (wt μ) (product G.A G.B)
def N (μ : I → ℝ) := errors (wt μ) (product G.A G.C)

def response (μ : I → ℝ) (B : I → Op H) (w : H) :=
  EV μ fun i => G.A i (B i w)

theorem boundedM (L : Law μ n) : Bounded (G.M μ) :=
  total_bounded (weights L) fun i =>
    error_effect (Tight.product (G.pair i i).ha (G.pair i i).hb (G.pair i i).ab)

theorem boundedN (L : Law μ n) : Bounded (G.N μ) :=
  total_bounded (weights L) fun i =>
    error_effect (Tight.product (G.pair i i).ha (G.pair i i).hc (G.pair i i).ac)

theorem total_eq (μ : I → ℝ) (B : I → Op H) (w : H) :
    total (wt μ) (product G.A B) w = (3:ℝ) • G.response μ B w := by
  simp only [total_apply, wt, product, LinearMap.comp_apply, response, EV, smul_sum, smul_smul]

theorem applyM (L : Law μ n) (w : H) :
    G.M μ w = (3 / 2:ℝ) • (w - G.response μ G.B w) := by
  rw [M, errors_apply (weights L), total_eq]
  module

theorem applyN (L : Law μ n) (w : H) :
    G.N μ w = (3 / 2:ℝ) • (w - G.response μ G.C w) := by
  rw [N, errors_apply (weights L), total_eq]
  module

theorem mix_resp (μ : I → ℝ) (w : H) :
    ⟪G.response μ G.B w, G.response μ G.C w⟫ = G.gramScore μ w := by
  simp only [response, EV_left, EV_right, gramScore, EE, mix, (G.pair _ _).cross]
  rw [E_swap]

def average (μ : I → ℝ) (t : ℝ) (w : H) :=
  t • G.response μ G.B w - G.response μ G.C w

def z (μ : I → ℝ) (w : H) :=
  3 / 4 * (1 - ⟪w, G.response μ G.B w⟫ - ⟪w, G.response μ G.C w⟫ + G.diagonal μ w)

theorem average_eq (μ : I → ℝ) (t : ℝ) (w : H) :
    G.average μ t w = EV μ (fun i => G.A i (t • G.B i w - G.C i w)) := by
  simp only [average, response, EV, map_sub, map_smul, smul_sub, smul_sum,
    sum_sub_distrib, smul_comm t]

theorem average_norm (L : Law μ n) {t : ℝ} (ht : 0 < t) {w : H} (hw : ⟪w, w⟫ = 1) :
    ‖G.average μ t w‖ ≤ t + 1 := by
  rw [average_eq]
  apply EV_bound L
  intro i
  rw [G.ref_norm L]
  apply (norm_sub_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  exact add_le_add (mul_le_of_le_one_right ht.le (norm_actor (G.pair i i).hb hw))
    (norm_actor (G.pair i i).hc hw)

theorem joint_bound (L : Law μ n) {w : H} (hw : ⟪w, w⟫ = 1) :
    3 * G.jointSq μ w ≤ 16 * G.z μ w := by
  have h := E_mono L (G.both_bound L w)
  simp only [hw, E_l, E_add, E_sub, E_const L] at h
  simp only [jointSq, z, response, EV_right, diagonal]
  unfold left right at h
  linarith only [h]

theorem gap_identity (L : Law μ n) (t : ℝ) {w : H} (hw : ⟪w, w⟫ = 1) :
    G.gapSq μ t w (G.average μ t w) =
      t ^ 2 + 1 - 2 * t * G.diagonal μ w - ⟪G.average μ t w, G.average μ t w⟫ := by
  have e (ξ : H) : E μ (fun i => ⟪t • G.B i w - G.C i w, G.A i ξ⟫) =
      ⟪G.average μ t w, ξ⟫ := by
    rw [average_eq, EV_left]
    exact E_congr fun i => ((G.pair i i).ha.symm _ _).symm
  simp only [gapSq, G.rGap_expand L, hw, mul_one, E_sub, E_add, E_l, E_const L, e, diagonal]
  ring

theorem pair_account (L : Law μ n) {w : H} (hw : ⟪w, w⟫ = 1) :
    ⟪G.M μ w, G.N μ w⟫ - ⟪w, G.M μ w⟫ - ⟪w, G.N μ w⟫ + 3 / 2 - G.z μ w =
      3 / 4 * (3 * G.gramScore μ w - G.diagonal μ w) := by
  simp only [G.applyM L, G.applyN L, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, hw, real_inner_comm w (G.response μ G.B w),
    mix_resp, z]
  ring

theorem gap_account (L : Law μ n) (t : ℝ) {w : H} (hw : ⟪w, w⟫ = 1) :
    3 * (t ^ 2 * ⟪w, G.M μ w⟫ + ⟪w, G.N μ w⟫ - 2 * t * G.z μ w) -
      ⟪t • G.M μ w - G.N μ w, t • G.M μ w - G.N μ w⟫ =
      9 / 4 * G.gapSq μ t w (G.average μ t w) := by
  rw [gap_identity G L t hw]
  simp only [G.applyM L, G.applyN L, average, z, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hw,
    real_inner_comm w (G.response μ G.B w), real_inner_comm w (G.response μ G.C w)]
  ring

end Game

end CHSH.Trip.W
