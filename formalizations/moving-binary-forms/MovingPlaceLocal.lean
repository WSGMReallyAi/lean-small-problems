module

public import MovingLocal
public import OAI.NumberTheory.Transcendence.Arith.Place.Value
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.HeightCriterion
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Specialize the moving-root local bound to the actual upstream number
field places, preserving both archimedean and nonarchimedean contributions.
Also verify the penalty step is bounded by a prime's logarithm and by the
logarithm of a nonunit algebraic integer's inverse absolute value. -/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Arith

open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

variable {K : Type} [Field K] [NumberField K]

open scoped Classical in
noncomputable def Place.triangleFactor (v : Place K) : ℝ :=
  if v.IsInf then 2 else 1

theorem Place.one_le_triangleFactor (v : Place K) : 1 ≤ v.triangleFactor := by
  classical
  unfold Place.triangleFactor
  split_ifs <;> norm_num

theorem Place.abv_add_le_factor (v : Place K) (a b : K) :
    v.abv (a+b) ≤ v.triangleFactor * max (v.abv a) (v.abv b) := by
  classical
  by_cases h : v.IsInf
  · rw [Place.triangleFactor, if_pos h]
    linarith [v.abv.add_le a b, le_max_left (v.abv a) (v.abv b),
      le_max_right (v.abv a) (v.abv b)]
  · rw [Place.triangleFactor, if_neg h, one_mul]
    exact v.isNonarchimedean h a b

theorem Place.abv_sub_le_factor (v : Place K) (a b : K) :
    v.abv (a-b) ≤ v.triangleFactor * max (v.abv a) (v.abv b) := by
  simpa only [sub_eq_add_neg, AbsoluteValue.map_neg] using v.abv_add_le_factor a (-b)

/-- The log-height contribution of x at a place is bounded by each
nonselected root difference, plus the explicit small root/difference costs. -/
theorem Place.moving_root_log (v : Place K) (x beta gamma : K)
    (hx : x ≠ beta) (hd : gamma ≠ beta)
    (hmin : v.abv (x-gamma) ≤ v.abv (x-beta)) :
    Real.log (max 1 (v.abv x)) ≤
      2 * Real.log v.triangleFactor + Real.log (v.abv (x-beta)) +
        Real.log (max 1 (v.abv beta)) +
        Real.log (max 1 (v.abv (gamma-beta))⁻¹) := by
  have ht : 0 < v.abv (x-beta) := v.abv.pos (sub_ne_zero.mpr hx)
  have hdelta : 0 < v.abv (gamma-beta) := v.abv.pos (sub_ne_zero.mpr hd)
  have hc := v.one_le_triangleFactor
  have hc0 : 0 < v.triangleFactor := by linarith
  have hsep : v.abv (gamma-beta) ≤ v.triangleFactor * v.abv (x-beta) := by
    rw [show gamma-beta = (x-beta)-(x-gamma) by ring]
    exact (v.abv_sub_le_factor _ _).trans_eq (by rw [max_eq_left hmin])
  have htri : v.abv x ≤ v.triangleFactor * max (v.abv (x-beta)) (v.abv beta) := by
    simpa only [sub_add_cancel] using v.abv_add_le_factor (x-beta) beta
  have hs := Erdos677.OpenAIBridge.local_height_estimate
    (v.abv x) (v.abv (x-beta)) (v.abv beta) (v.abv (gamma-beta))
    v.triangleFactor ht hdelta hc hsep htri
  have hlog := Real.log_le_log
    (show 0 < max 1 (v.abv x) from lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hs
  have hb0 : 0 < max 1 (v.abv beta) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hd0 : 0 < max 1 (v.abv (gamma-beta))⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [Real.log_mul (by positivity) hd0.ne', Real.log_mul (by positivity) hb0.ne',
    Real.log_mul (by positivity) ht.ne', Real.log_pow] at hlog
  norm_num at hlog
  exact hlog

theorem FinPlace.log_step_eq_penalty_step (v : FinPlace K) :
    Real.log v.step = OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step (Place.fin v) := by
  unfold FinPlace.step OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step
  rw [Real.log_rpow (by exact_mod_cast v.resPrime.property.pos)]
  ring

theorem FinPlace.penalty_step_le_neg_log (v : FinPlace K) {x : K} (hx : x ≠ 0)
    (h : v.abv x < 1) : OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step (Place.fin v) ≤ -Real.log (v.abv x) := by
  have ht : 0 < v.abv x := v.abv.pos hx
  have hinv : 1 < v.abv x⁻¹ := by
    rw [map_inv₀]
    exact (one_lt_inv₀ ht).mpr h
  have hs : v.step ≤ v.abv x⁻¹ := by
    apply le_of_not_gt
    intro hlt
    exact (not_le.mpr hinv) ((v.abv_lt_step_iff _).mp hlt)
  have hlog := Real.log_le_log v.step_pos hs
  rw [v.log_step_eq_penalty_step, map_inv₀, Real.log_inv] at hlog
  exact hlog

theorem FinPlace.penalty_step_le_log_prime (v : FinPlace K) :
    OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step (Place.fin v) ≤ Real.log (v.resPrime.val : ℝ) := by
  unfold OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step
  apply div_le_self
  · exact Real.log_nonneg (by exact_mod_cast v.resPrime.property.one_le)
  · exact_mod_cast v.e_pos

#print axioms Place.moving_root_log
#print axioms FinPlace.penalty_step_le_neg_log
#print axioms FinPlace.penalty_step_le_log_prime

end OAI.NumberTheory.Transcendence.Arith
