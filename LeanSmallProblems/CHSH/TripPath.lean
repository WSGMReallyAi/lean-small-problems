module
public import LeanSmallProblems.CHSH.TripPrior

/-! # A three-coordinate ball from a path of four contractions -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.Path

open scoped RealInnerProductSpace
open CHSH.Quantum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {R S T W : Op H}

def Flip (R T : Op H) := ∀ x, R (T x) = -T (R x)

theorem Flip.symm (h : Flip R T) : Flip T R := fun x => by rw [h x, neg_neg]

theorem perpendicular (r : Observable R) (t : Observable T) (k : Flip R T) (x : H) :
    ⟪R x, T x⟫ = 0 := by
  have h := r.symm x (T x)
  rw [k x, inner_neg_right, ← t.symm x (R x), real_inner_comm (R x)] at h
  linarith only [h]

/-- The two missing same-owner commutations are not assumed. -/
structure Law (R S T W : Op H) : Prop where
  first : Observable R
  second : Observable S
  third : Observable T
  fourth : Observable W
  st : Function.Commute S T
  rt : Flip R T
  rw : Flip R W
  sw : Flip S W

theorem two_term (r : Observable R) (t : Observable T) (k : Flip R T)
    {w : H} (hw : ⟪w, w⟫ = 1) (a c : ℝ) :
    ⟪a • R w + c • T w, a • R w + c • T w⟫ ≤ a ^ 2 + c ^ 2 := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (R w) (T w), perpendicular r t k]
  linarith only [mul_le_mul_of_nonneg_left ((r.bound w).trans_eq hw) (sq_nonneg a),
    mul_le_mul_of_nonneg_left ((t.bound w).trans_eq hw) (sq_nonneg c)]

theorem three_term {u v w : H} {a b c d : ℝ} (hu : ⟪u, u⟫ = 1)
    (hv : ⟪w, w⟫ ≤ 1) (hw : ⟪v, w⟫ = a)
    (h : ⟪v, v⟫ ≤ c ^ 2 + d ^ 2) :
    (⟪u, v⟫ + b * ⟪u, w⟫) ^ 2 ≤ c ^ 2 + d ^ 2 + b ^ 2 + 2 * b * a := by
  have e := real_inner_mul_inner_self_le u (v + b • w)
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm v w, hw, hu] at e
  linarith only [e, h, mul_le_mul_of_nonneg_left hv (sq_nonneg b)]

namespace Law
variable (L : Law R S T W)
include L

theorem reverse : Law W T S R :=
  ⟨L.fourth, L.third, L.second, L.first, L.st.symm, L.sw.symm, L.rw.symm, L.rt.symm⟩

theorem ordered (w : H) (hw : ⟪w, w⟫ = 1) (a b c : ℝ) :
    (a * ⟪R w, S w⟫ + b * ⟪T w, W w⟫ + c * ⟪S w, T w⟫) ^ 2 ≤
      a ^ 2 + b ^ 2 + c ^ 2 + 2 * a * b * ⟪S (R w), W (T w)⟫ := by
  have st : ⟪S (T w), W (T w)⟫ = 0 := perpendicular L.second L.fourth L.sw _
  have e : ⟪S (a • R w + c • T w), W (T w)⟫ = a * ⟪S (R w), W (T w)⟫ := by
    rw [map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      st, mul_zero, add_zero]
  have q := three_term (b := b) hw
    ((L.fourth.bound (T w)).trans ((L.third.bound w).trans_eq hw)) e
    ((L.second.bound _).trans (two_term L.first L.third L.rt hw a c))
  rw [← L.second.symm, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    ← L.fourth.symm, real_inner_comm (R w), real_inner_comm (T w) (W w)] at q
  linarith only [q]

theorem cancel (w : H) : ⟪S (R w), W (T w)⟫ = -⟪T (W w), R (S w)⟫ := by
  rw [L.second.symm, L.sw _, inner_neg_right, L.st w, L.first.symm, L.rw _,
    inner_neg_right, L.rt (S w), map_neg, inner_neg_right, neg_neg, ← L.fourth.symm,
    ← L.third.symm]

theorem ball_support (w : H) (hw : ⟪w, w⟫ = 1) (a b c : ℝ) :
    (a * ⟪R w, S w⟫ + b * ⟪T w, W w⟫ + c * ⟪S w, T w⟫) ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  have e := L.ordered w hw a b c
  have d := L.reverse.ordered w hw b a c
  rw [real_inner_comm (R w) (S w), real_inner_comm (T w) (W w),
    real_inner_comm (S w) (T w)] at d
  rw [L.cancel] at e
  linarith only [e, d]

theorem ball (w : H) (hw : ⟪w, w⟫ = 1) :
    ⟪R w, S w⟫ ^ 2 + ⟪T w, W w⟫ ^ 2 + ⟪S w, T w⟫ ^ 2 ≤ 1 := by
  have h := L.ball_support w hw ⟪R w, S w⟫ ⟪T w, W w⟫ ⟪S w, T w⟫
  nlinarith only [h]

end Law

theorem Law.support (L : Law R S T W) (w : H) (hw : ⟪w, w⟫ = 1)
    (x y z d : ℝ) :
    (x * ⟪w, R w⟫ + y * ⟪w, S w⟫ + z * ⟪w, T w⟫ + d * ⟪w, W w⟫) ^ 2 ≤
      x ^ 2 + y ^ 2 + z ^ 2 + d ^ 2 + 2 * Real.sqrt ((x * y) ^ 2 + (z * d) ^ 2 + (y * z) ^ 2) := by
  let p := x • R w + y • S w + z • T w + d • W w
  have b := Real.le_sqrt_of_sq_le (L.ball_support w hw (x * y) (z * d) (y * z))
  have h := real_inner_mul_inner_self_le w p
  simp only [p, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (R w) (S w), real_inner_comm (R w) (T w), real_inner_comm (R w) (W w),
    real_inner_comm (S w) (T w), real_inner_comm (S w) (W w), real_inner_comm (T w) (W w),
    perpendicular L.first L.third L.rt, perpendicular L.first L.fourth L.rw,
    perpendicular L.second L.fourth L.sw, hw] at h
  linarith only [h, b, mul_le_mul_of_nonneg_left ((L.first.bound w).trans_eq hw) (sq_nonneg x),
    mul_le_mul_of_nonneg_left ((L.second.bound w).trans_eq hw) (sq_nonneg y),
    mul_le_mul_of_nonneg_left ((L.third.bound w).trans_eq hw) (sq_nonneg z),
    mul_le_mul_of_nonneg_left ((L.fourth.bound w).trans_eq hw) (sq_nonneg d)]

theorem Law.vertex (L : Law R S T W) (w : H) (hw : ⟪w, w⟫ = 1) {t : ℝ} (ht : 0 < t) :
    t * (t + 1) * ⟪w, R w⟫ + t * ⟪w, S w⟫ + t * ⟪w, T w⟫ + (t + 1) * ⟪w, W w⟫ ≤ (t + 1) ^ 2 := by
  have h := L.support w hw (t * (t + 1)) t t (t + 1)
  have e : (t * (t + 1) * t) ^ 2 + (t * (t + 1)) ^ 2 + (t * t) ^ 2 =
      (t * (1 + t + t ^ 2)) ^ 2 := by ring
  rw [e, Real.sqrt_sq (by positivity)] at h
  apply le_of_sq_le_sq _ (sq_nonneg _)
  linarith only [h]

end CHSH.Trip.Path
