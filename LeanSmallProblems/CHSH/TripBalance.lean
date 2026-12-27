module
public import LeanSmallProblems.CHSH.TripLocal

/-! # A mixed Gram identity from two orders of using cross-receiver commutation -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.W

open scoped RealInnerProductSpace
open CHSH.Quantum
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype I]
  {μ : I → ℝ} {n : I → Vec} (G : Game H n)

omit [Fintype I] in
theorem unit_dot {v w : H} {a : ℝ} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ a) :
    |⟪v, w⟫| ≤ a :=
  le_trans (abs_real_inner_le_norm _ _) (le_trans
    (mul_le_of_le_one_left (norm_nonneg _) hv) hw)

namespace Game

omit [Fintype I] in
theorem norm_actor {U : Op H} (h : Observable U) {w : H} (hw : ⟪w, w⟫ = 1) :
    ‖U w‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [← real_inner_self_eq_norm_sq, one_pow]
  exact (h.bound w).trans_eq hw

omit [Fintype I] in
theorem gram {w : H} (hw : ⟪w, w⟫ = 1) (i j : I) :
    ⟪G.A i w, G.A j w⟫ = ⟪n i, n j⟫ := by
  have h := G.pair i j
  have e := congrArg (fun z => ⟪w, z⟫) (h.spin w)
  simp only [inner_add_right, real_inner_smul_right, ← h.ha.symm w (G.A j w),
    ← h.hd.symm w (G.A i w), real_inner_comm (G.A i w) (G.A j w), hw] at e
  linarith only [e]

def toB (w : H) (i j : I) := ⟪G.A i w, G.B j w⟫
def toC (w : H) (i j : I) := ⟪G.A i w, G.C j w⟫

theorem local_forced (L : Law μ n) {w : H} (hw : ⟪w, w⟫ = 1) (i j : I) :
    |G.toB w i j + G.toC w i j - ⟪n i, n j⟫ * (1 + G.mix w j j)| ≤
    ‖G.both w j‖ := by
  have aa : ⟪G.A i w, G.A j (G.B j (G.C j w))⟫ =
      ⟪n i, n j⟫ * G.mix w j j := by
    have e := (G.pair i j).spin (G.B j (G.C j w))
    have h := G.pair i j
    have k := G.pair j j
    have ev := congrArg (fun x => ⟪w, x⟫) e
    have hb := (G.pair j i).db
    have hc := h.ac
    have aux : ⟪G.A j w, G.A i (G.B j (G.C j w))⟫ =
        ⟪G.A i w, G.A j (G.B j (G.C j w))⟫ := by
      rw [hb _, hc _, ← k.hb.symm, ← k.hc.symm,
        ← k.ab w, ← k.ac (G.B j w), ← k.bc w, real_inner_comm (G.A i w)]
    simp only [inner_add_right, real_inner_smul_right, ← h.ha.symm w _, ← h.hd.symm w _,
      ← k.hb.symm w (G.C j w), aux] at ev
    unfold mix
    linarith only [ev]
  have e := unit_dot (norm_actor (G.pair i i).ha hw)
    (G.ref_norm L j (G.both w j)).le
  have eq : ⟪G.A i w, G.A j (G.both w j)⟫ =
      -(G.toB w i j + G.toC w i j - ⟪n i, n j⟫ * (1 + G.mix w j j)) := by
    rw [both, map_add, map_sub, G.ref_sq L, inner_add_right, inner_sub_right, aa,
      G.gram hw, plus, inner_add_right, toB, toC]
    ring
  rwa [eq, abs_neg] at e

def dB (t : ℝ) (w ξ : H) (i : I) :=
  G.B i ξ - (t + 1) • G.A i w + G.plus w i

def dC (t : ℝ) (w ξ : H) (i : I) :=
  G.C i ξ - t • G.plus w i + (t + 1) • G.A i w

def balance (t : ℝ) (w : H) (i j : I) :=
  (2 * t + 1) * G.mix w i j + G.mix w j i +
  (t + 1) * (2 * ⟪n i, n j⟫ - G.toB w i j - 2 * G.toC w i j - G.toB w j i)

omit [Fintype I] in
theorem mixed_identity (t : ℝ) (ξ : H) {w : H} (hw : ⟪w, w⟫ = 1) (i j : I) :
    G.balance t w i j =
      ⟪G.dB t w ξ i, G.C j w⟫ - ⟪G.B i w, G.dC t w ξ j⟫ -
      ⟪G.A i w, G.dB t w ξ j⟫ + ⟪G.A i w, G.dC t w ξ j⟫ -
      ⟪G.vecGap t w ξ i, G.B j w⟫ + ⟪G.vecGap t w ξ i, G.C j w⟫ := by
  have e : ⟪G.B i ξ, G.C j w⟫ = ⟪G.B i w, G.C j ξ⟫ := by
    have h := G.pair i j
    rw [h.hb.symm, h.bc w, ← h.hc.symm, real_inner_comm (G.B i w)]
  have eb : ⟪G.A i ξ, G.B j w⟫ = ⟪G.A i w, G.B j ξ⟫ := by
    rw [(G.pair i i).ha.symm, (G.pair j i).db w, ← (G.pair j j).hb.symm,
      real_inner_comm (G.A i w)]
  have ec : ⟪G.A i ξ, G.C j w⟫ = ⟪G.A i w, G.C j ξ⟫ := by
    rw [(G.pair i i).ha.symm, (G.pair i j).ac w, ← (G.pair j j).hc.symm,
      real_inner_comm (G.A i w)]
  simp only [balance, dB, dC, vecGap, plus, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, toB, toC, mix,
    real_inner_comm (G.B j w) (G.C i w), real_inner_comm (G.A j w) (G.B i w), G.gram hw,
    e, eb, ec]
  ring

end Game

end CHSH.Trip.W
