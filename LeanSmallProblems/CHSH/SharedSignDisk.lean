module
public import LeanSmallProblems.CHSH.SharedSignMotion

/-! # The joint disk for the two signed groups, from commuting projections -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.SignQuantum

open scoped RealInnerProductSpace
variable {H I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [Fintype I] [Fintype J]

theorem split_tangent (M : Event H) (x y : H) (t : ℝ) :
    2 * t * ⟪x, y⟫ ≤
      t ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) + (1 - t ^ 2) * (‖M.neg.op x‖ ^ 2 + ‖M.op y‖ ^ 2) := by
  have h := sq_nonneg ‖t • M.op x - M.op y‖
  have k := sq_nonneg ‖M.neg.op x - t • M.neg.op y‖
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, mul_pow, Real.norm_eq_abs, sq_abs] at h
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs,
    sq_abs] at k
  rw [← M.pythag x, ← M.pythag y, ← M.split x y]
  linarith only [h, k]

namespace Arm
variable (A : Arm I H)

theorem tangent (v : H) {t : ℝ} (ht : t ^ 2 ≤ 1) (K : H →ₗ[ℝ] H)
    (hb : ∀ w, ‖K w‖ ^ 2 ≤ ‖w‖ ^ 2)
    (hm : ∀ i w, (A.click i).op (K w) = K ((A.click i).op w)) :
    2 * t * ⟪A.group.op v, K (A.first.op v)⟫ ≤
      t ^ 2 * (‖A.group.op v‖ ^ 2 + ‖A.group.op (K (A.first.op v))‖ ^ 2) +
      (1 - t ^ 2) * (A.miss v + A.wrong v) := by
  have h (i : I) : 2 * t * ⟪(A.piece i).op v, K (A.first.op v)⟫ ≤
      t ^ 2 * (‖(A.piece i).op v‖ ^ 2 + ‖(A.piece i).op (K (A.first.op v))‖ ^ 2) +
      (1 - t ^ 2) * (‖(A.click i).neg.op ((A.piece i).op v)‖ ^ 2 +
        ‖(A.click i).op (A.first.op v)‖ ^ 2) := by
    have hs := split_tangent (A.click i) ((A.piece i).op v)
      ((A.piece i).op (K (A.first.op v))) t
    rw [Event.both, A.comm, hm] at hs
    have hc := ((A.piece i).contract (K ((A.click i).op (A.first.op v)))).trans (hb _)
    linarith only [hs, mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ht)]
  have hs := sum_le_sum (s := univ) fun i _ => h i
  simp only [← mul_sum, sum_add_distrib, ← sum_inner, A.total, A.energy] at hs
  exact hs

end Arm

namespace Pair
variable (A : Pair I J H) (v : H)

theorem walk_tangent (hv : ‖v‖ ^ 2 = 1) {t : ℝ} (ht : t ^ 2 ≤ 1) (n : ℕ) :
    2 * t * ⟪A.motion.walk n 0 v, A.diff v⟫ ≤
      (A.U v + A.L v) + (2 - (A.U v + A.L v)) * t ^ 2 := by
  let K := A.motion.walk n 0
  have hb : ∀ w, ‖K w‖ ^ 2 ≤ ‖w‖ ^ 2 := A.motion.walk_bound n 0
  have hp := A.a.tangent v ht K hb fun i w => A.motion.walk_comm (A.respects_a i) n 0 w
  have hm : ∀ w, ‖(-K) w‖ ^ 2 ≤ ‖w‖ ^ 2 := by simpa using hb
  have hq := A.b.tangent v ht (-K) hm fun j w => by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg]
    exact congrArg Neg.neg (A.motion.walk_comm (A.respects_b j) n 0 w)
  rw [LinearMap.neg_apply, map_neg, inner_neg_right, norm_neg] at hq
  have h1 := (A.a.group.contract _).trans (hb (A.a.first.op v))
  have h2 := (A.b.group.contract _).trans (hb (A.b.first.op v))
  change 2 * t * ⟪K v, A.diff v⟫ ≤ _
  rw [A.score_identity v (A.motion.walk_adj n 0)]
  unfold U L
  have he : ‖A.a.group.op v‖ ^ 2 + ‖A.b.group.op v‖ ^ 2 +
      ‖A.a.group.op (K (A.a.first.op v))‖ ^ 2 +
      ‖A.b.group.op (K (A.b.first.op v))‖ ^ 2 ≤ 2 := by
    linarith only [hv, A.total v, A.totalFirst v, h1, h2]
  linarith only [hp, hq, mul_le_mul_of_nonneg_left he (sq_nonneg t)]

theorem read_tangent (hv : ‖v‖ ^ 2 = 1) (C : Event H) (hc : A.central C)
    {t : ℝ} (ht : 0 < t) (ht' : t ^ 2 ≤ 1) :
    2 * t * A.read v C ≤ (A.U v + A.L v) + (2 - (A.U v + A.L v)) * t ^ 2 := by
  rw [mul_comm (2 * t), ← le_div_iff₀ (by positivity : 0 < 2 * t)]
  apply A.read_transfer v hv C hc
  intro n
  rw [le_div_iff₀ (by positivity : 0 < 2 * t), mul_comm]
  exact A.walk_tangent v hv ht' n

theorem disk (hv : ‖v‖ ^ 2 = 1) (C : Event H) (hc : A.central C)
    (he : A.U v + A.L v ≤ 1) (hr : 0 ≤ A.read v C) :
    A.read v C ^ 2 + (1 - (A.U v + A.L v)) ^ 2 ≤ 1 := by
  have ha := A.U_nonneg v
  have hb := A.L_nonneg v
  rcases hr.eq_or_lt with h0|hpos
  · rw [← h0]
    nlinarith only [he, ha, hb]
  have hr1 := A.read_tangent v hv C hc (t := 1) (by norm_num) (by norm_num)
  let d := 2 - (A.U v + A.L v)
  have hd : 0 < d := by unfold d; linarith
  have hle : A.read v C / d ≤ 1 := by rw [div_le_iff₀ hd]; unfold d; linarith
  have ht := div_pos hpos hd
  have ht' : (A.read v C / d) ^ 2 ≤ 1 := by nlinarith
  have h := A.read_tangent v hv C hc ht ht'
  change _ ≤ A.U v + A.L v + d * _ at h
  field_simp at h
  unfold d at h
  nlinarith only [h]

theorem joint_max (hv : ‖v‖ ^ 2 = 1) (C : Event H) (hc : A.central C) :
    A.read v C - (A.U v + A.L v) ≤ √2 - 1 := by
  have h : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < √2 - 1 := by nlinarith [Real.sqrt_nonneg 2]
  have hu : (√2 - 1) ^ 2 ≤ 1 := by nlinarith
  have t := A.read_tangent v hv C hc hp hu
  have e : (√2 - 1) ^ 2 = 1 - 2 * (√2 - 1) := by linarith
  rw [e] at t
  apply le_of_mul_le_mul_left _ hp
  linarith only [t, e]

end Pair

end CHSH.Quantum.Shared.SignQuantum
