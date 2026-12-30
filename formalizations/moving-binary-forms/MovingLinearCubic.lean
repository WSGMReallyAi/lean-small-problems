module
public import MovingIntegralInputs

/-! Unconditional moving-form estimate for any product of three
integer linear factors with distinct roots, including the trace
polynomial (T-2)(T+2)(d*T-c). -/

@[expose] public section
namespace OAI.NumberTheory.Vojta.Geometry
open Finset OAI.NumberTheory.Transcendence.Arith

structure LinearCubicPoint where
  A : ℤ
  B : ℤ
  C : ℤ
  D : ℤ
  E : ℤ
  F : ℤ
  q : ℚ
  hA : A ≠ 0
  hC : C ≠ 0
  hE : E ≠ 0
  hAC : A*D ≠ B*C
  hAE : A*F ≠ B*E
  hCE : C*F ≠ D*E
  hv1 : A*q.num + B*q.den ≠ 0
  hv2 : C*q.num + D*q.den ≠ 0
  hv3 : E*q.num + F*q.den ≠ 0

namespace LinearCubicPoint
def scale (s : LinearCubicPoint) : ℤ := s.A*s.C*s.E

def value (s : LinearCubicPoint) : ℤ :=
  s.q.den * (s.A*s.q.num+s.B*s.q.den) *
    (s.C*s.q.num+s.D*s.q.den) * (s.E*s.q.num+s.F*s.q.den)

def coeffBound (s : LinearCubicPoint) : ℕ :=
  1+s.A.natAbs+s.B.natAbs+s.C.natAbs+s.D.natAbs+s.E.natAbs+s.F.natAbs

noncomputable def βInt (s : LinearCubicPoint) : Fin 3 → ℤ :=
  ![-s.B*s.C*s.E,-s.D*s.A*s.E,-s.F*s.A*s.C]

noncomputable def roots (s : LinearCubicPoint) (j : Fin 3) : ℚ := s.βInt j

noncomputable def cost (s : LinearCubicPoint) : ℝ := 1 + Real.log s.coeffBound

theorem bound_pos (s : LinearCubicPoint) : 0 < s.coeffBound := by
  unfold coeffBound; omega

theorem cost_ge (s : LinearCubicPoint) : 1 ≤ s.cost := by
  have hh : (1 : ℝ) ≤ s.coeffBound := by exact_mod_cast s.bound_pos
  unfold cost
  linarith [Real.log_nonneg hh]

theorem scale_ne (s : LinearCubicPoint) : s.scale ≠ 0 :=
  mul_ne_zero (mul_ne_zero s.hA s.hC) s.hE

theorem value_ne (s : LinearCubicPoint) : s.value ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (Int.natCast_ne_zero.mpr s.q.den_ne_zero) s.hv1) s.hv2) s.hv3

theorem den_dvd_value (s : LinearCubicPoint) : (s.q.den : ℤ) ∣ s.value := by
  unfold value
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

theorem roots_integral (s : LinearCubicPoint) (j : Fin 3) : IsIntegral ℤ (s.roots j) := by
  unfold roots
  exact isIntegral_intCast (R := ℤ) (B := ℚ) _

theorem roots_injective (s : LinearCubicPoint) : Function.Injective s.roots := by
  intro i j h
  have h' : s.βInt i = s.βInt j := by
    unfold roots at h
    exact_mod_cast h
  fin_cases i <;> fin_cases j <;> simp [βInt,s.hA,s.hC,s.hE] at h' ⊢
  all_goals first | rfl | exfalso
  · apply s.hAC
    linear_combination -h'
  · apply s.hAE
    apply mul_right_cancel₀ s.hC
    linear_combination -h'
  · apply s.hAC
    linear_combination h'
  · apply s.hCE
    apply mul_right_cancel₀ s.hA
    linear_combination -h'
  · apply s.hAE
    apply mul_right_cancel₀ s.hC
    linear_combination h'
  · apply s.hCE
    apply mul_right_cancel₀ s.hA
    linear_combination h'

theorem root_product (s : LinearCubicPoint) :
    ∏ j, ((s.scale : ℚ)*s.q - s.roots j) =
      (s.scale : ℚ)^2 * (s.value : ℚ) / (s.q.den : ℚ)^4 := by
  rw [Fin.prod_univ_three]
  simp [roots,βInt,scale,value]
  have hq : (s.q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.q.den_ne_zero
  have hq' : s.q * (s.q.den : ℚ) = s.q.num := Rat.mul_den_eq_num s.q
  rw [← hq']
  field_simp

theorem height_of_three_bounded (s : LinearCubicPoint) (z : ℤ)
    (hz : z.natAbs ≤ s.coeffBound^3) : height (z : ℚ) ≤ 3*s.cost := by
  have hB : 1 ≤ (s.coeffBound : ℝ) := by exact_mod_cast s.bound_pos
  have hB3 : 1 ≤ (s.coeffBound : ℝ)^3 := one_le_pow₀ hB
  rw [height_intCast]
  have hh : Real.log (max 1 ‖z‖) ≤ Real.log ((s.coeffBound : ℝ)^3) := by
    apply Real.log_le_log (by positivity)
    apply max_le hB3
    rw [Int.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hz
  rw [Real.log_pow] at hh
  norm_num at hh
  unfold cost
  linarith

theorem scale_height (s : LinearCubicPoint) : height (s.scale : ℚ) ≤ 3*s.cost := by
  apply s.height_of_three_bounded
  unfold scale
  simp only [Int.natAbs_mul,pow_succ,pow_zero,one_mul]
  have hA : s.A.natAbs ≤ s.coeffBound := by unfold coeffBound; omega
  have hC : s.C.natAbs ≤ s.coeffBound := by unfold coeffBound; omega
  have hE : s.E.natAbs ≤ s.coeffBound := by unfold coeffBound; omega
  exact Nat.mul_le_mul (Nat.mul_le_mul hA hC) hE

theorem roots_height (s : LinearCubicPoint) (j : Fin 3) : height (s.roots j) ≤ 3*s.cost := by
  unfold roots
  apply s.height_of_three_bounded
  have hA : s.A.natAbs ≤ s.coeffBound := by unfold coeffBound; omega
  have hB : s.B.natAbs ≤ s.coeffBound := by unfold coeffBound; omega
  have hC : s.C.natAbs ≤ s.coeffBound := by unfold coeffBound; omega
  have hD : s.D.natAbs ≤ s.coeffBound := by unfold coeffBound; omega
  have hE : s.E.natAbs ≤ s.coeffBound := by unfold coeffBound; omega
  have hF : s.F.natAbs ≤ s.coeffBound := by unfold coeffBound; omega
  fin_cases j <;> simp [βInt,Int.natAbs_mul,pow_succ] <;>
    first | exact Nat.mul_le_mul (Nat.mul_le_mul hB hC) hE
          | exact Nat.mul_le_mul (Nat.mul_le_mul hD hA) hE
          | exact Nat.mul_le_mul (Nat.mul_le_mul hF hA) hC

end LinearCubicPoint

theorem uniform_moving_linear_cubic (eta : ℝ) (heta : 0 < eta) :
    ∃ C : ℝ, ∀ s : LinearCubicPoint,
       (2-eta)*rationalLogHeight s.q ≤ logRad s.value + C*s.cost := by
  obtain ⟨C,hC⟩ := uniform_integral_root_data (F := fun _ : LinearCubicPoint => ℚ)
    (A := Fin 3) ⟨1,fun _ => by simp⟩ LinearCubicPoint.roots
    LinearCubicPoint.scale LinearCubicPoint.value LinearCubicPoint.q LinearCubicPoint.cost
    LinearCubicPoint.cost_ge 3 (by norm_num) LinearCubicPoint.scale_ne LinearCubicPoint.value_ne
    LinearCubicPoint.scale_height LinearCubicPoint.roots_height
    (fun s => by simp [NumberField.discr_rat]; linarith [s.cost_ge])
    LinearCubicPoint.roots_injective LinearCubicPoint.roots_integral LinearCubicPoint.den_dvd_value
    (fun s => by simpa using s.root_product) eta heta
  refine ⟨C,fun s => ?_⟩
  simpa using hC s

#print axioms uniform_moving_linear_cubic
end OAI.NumberTheory.Vojta.Geometry
