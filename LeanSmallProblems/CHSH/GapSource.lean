module
public import LeanSmallProblems.CHSH.GapEllipse
public import LeanSmallProblems.CHSH.CenteredReadouts

/-! # Born probabilities and the ellipse bound in an arbitrary commuting source -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Gap

open CHSH.Centered
open scoped RealInnerProductSpace

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A : X → Type*} [∀ i, Fintype (A i)]

namespace Axes
variable (B : Probe Bool H)

def U (v : H) := B.P v + B.Q true v - v
def V (v : H) := B.P v - B.Q true v

theorem second (v : H) : ⟪v, B.Q true v⟫ = ‖B.Q true v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, B.symmQ, B.idemQ]

theorem cross (v : H) : ⟪U B v, V B v⟫ = 0 := by
  simp only [U, V, inner_sub_left, inner_add_left, inner_sub_right,
    real_inner_self_eq_norm_sq, B.expect, second]
  rw [real_inner_comm (B.Q true v)]
  ring

theorem total (v : H) : ‖U B v‖ ^ 2 + ‖V B v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [U, V, norm_sub_sq_real, norm_add_sq_real, norm_sub_sq_real, inner_add_left,
    real_inner_comm v (B.P v), real_inner_comm v (B.Q true v), B.expect, second]
  ring

theorem first_le (v : H) : ‖B.P v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have h := sq_nonneg ‖v - B.P v‖
  rw [norm_sub_sq_real, B.expect] at h
  linarith

theorem second_le (v : H) : ‖B.Q true v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have h := sq_nonneg ‖v - B.Q true v‖
  rw [norm_sub_sq_real, second] at h
  linarith

theorem sos (v : H) (a b : ℝ) :
    2 * (a * ⟪v, U B v⟫ + b * ⟪v, V B v⟫) ≤
      ‖v‖ ^ 2 + a ^ 2 * ‖U B v‖ ^ 2 + b ^ 2 * ‖V B v‖ ^ 2 := by
  have h := sq_nonneg ‖v - (a • U B v + b • V B v)‖
  rw [norm_sub_sq_real, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    cross, inner_add_right, real_inner_smul_right, real_inner_smul_right] at h
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  linarith

theorem point_bound (v : H) (a b : ℝ) :
    2 * (a * |‖B.P v‖ ^ 2 + ‖B.Q true v‖ ^ 2 - ‖v‖ ^ 2| +
      b * |‖B.P v‖ ^ 2 - ‖B.Q true v‖ ^ 2|) ≤
        ‖v‖ ^ 2 + a ^ 2 * ‖U B v‖ ^ 2 + b ^ 2 * ‖V B v‖ ^ 2 := by
  have hU : ⟪v, U B v⟫ = ‖B.P v‖ ^ 2 + ‖B.Q true v‖ ^ 2 - ‖v‖ ^ 2 := by
    rw [U,inner_sub_right,inner_add_right,B.expect,second,real_inner_self_eq_norm_sq]
  have hV : ⟪v, V B v⟫ = ‖B.P v‖ ^ 2 - ‖B.Q true v‖ ^ 2 := by
    rw [V,inner_sub_right,B.expect,second]
  rw [← hU,← hV, abs_eq_max_neg, abs_eq_max_neg]
  rcases le_total (-⟪v, U B v⟫) ⟪v, U B v⟫ with hu | hu <;>
    rcases le_total (-⟪v, V B v⟫) ⟪v, V B v⟫ with hv | hv <;>
    first | rw [max_eq_left hu] | rw [max_eq_right hu]
  all_goals first | rw [max_eq_left hv] | rw [max_eq_right hv]
  all_goals linarith only [sos B v a b,sos B v a (-b),sos B v (-a) b,sos B v (-a) (-b)]

end Axes

open Axes
namespace Born
variable (S : Strategy Bool H X A)

def vec (i : X) (a : A i) := S.op i a S.state

def row (i : X) : Row (A i) where
  m a := ‖vec S i a‖ ^ 2
  r a := ‖S.B.P (vec S i a)‖ ^ 2
  s a := ‖S.B.Q true (vec S i a)‖ ^ 2
  total := S.norm_id i S.state |>.trans S.unit
  r0 _ := sq_nonneg _
  s0 _ := sq_nonneg _
  r1 _ := first_le S.B _
  s1 _ := second_le S.B _

def table : Table X A where
  row := row S
  r := ‖S.B.P S.state‖ ^ 2
  s := ‖S.B.Q true S.state‖ ^ 2
  left i := by
    simpa only [Row.R, row, vec, S.commP] using S.norm_id i (S.B.P S.state)
  right i := by
    simpa only [Row.S, row, vec, S.commQ] using S.norm_id i (S.B.Q true S.state)

def param := ‖U S.B S.state‖ ^ 2

theorem bounds : 0 ≤ param S ∧ param S ≤ 1 :=
  ⟨sq_nonneg _,by unfold param; linarith [total S.B S.state,S.unit,sq_nonneg ‖V S.B S.state‖]⟩

theorem necessary (i : X) : Oval (param S) ((table S).p i) ((table S).q i) := by
  refine ⟨(bounds S).1,(bounds S).2,(row S i).p0,(row S i).q0,fun a b => ?_⟩
  have h := sum_le_sum (s := univ) fun r _ => point_bound S.B (vec S i r) a b
  have h1 : ∑ r, ‖U S.B (vec S i r)‖ ^ 2 = param S := by
    simpa only [param, vec, U, map_sub, map_add, S.commP, S.commQ] using
      S.norm_id i (U S.B S.state)
  have h2 : ∑ r, ‖V S.B (vec S i r)‖ ^ 2 = 1 - param S := by
    have ht : ‖V S.B S.state‖ ^ 2 = 1 - param S := by
      unfold param
      linarith [total S.B S.state,S.unit]
    rw [← ht]
    simpa only [vec, V, map_sub, S.commP, S.commQ] using S.norm_id i (V S.B S.state)
  have hn : ∑ r, ‖vec S i r‖ ^ 2 = 1 := (row S i).total
  simp only [sum_add_distrib, ← mul_sum, hn, h1, h2] at h
  exact h

end Born

end CHSH.Gap
