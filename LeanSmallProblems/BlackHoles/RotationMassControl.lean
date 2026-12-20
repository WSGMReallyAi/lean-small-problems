module
public import LeanSmallProblems.BlackHoles.RotationBranch
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp

/-! # Local spin feedback and exact recovery of the prescribed mass, charges and spins -/
@[expose] public section
noncomputable section
namespace RotationMassControl
open Filter Topology

variable {U J : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [CompleteSpace J]

/-- C is the mass factor minus one. No smallness assumption on its derivative. -/
theorem feedback {C : (U × J) × J → ℝ} (ha : AnalyticAt ℝ C 0) (hc : C 0 = 0) :
    ∃ k : U × J → J, AnalyticAt ℝ k 0 ∧ k 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0 : U × J), k x = (1 + C (x, k x)) • x.2) ∧
      ∀ᶠ z in 𝓝 (0 : (U × J) × J), z.2 = (1 + C z) • z.1.2 → z.2 = k z.1 := by
  let j := ContinuousLinearMap.snd ℝ U J
  let π := ContinuousLinearMap.fst ℝ (U × J) J
  let q := ContinuousLinearMap.snd ℝ (U × J) J
  let A := (ContinuousLinearMap.inr ℝ (U × J) J).comp (j.comp π)
  let i := (ContinuousLinearMap.id ℝ (U × J)).prod j
  let F := id - C • (⇑A)
  have hf : AnalyticAt ℝ F 0 := analyticAt_id.sub (ha.smul (A.analyticAt 0))
  have h0 : F 0 = 0 := by simp [F]
  have hd : fderiv ℝ F 0 = 1 - 0 := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) (0 : (U × J) × J)).sub
      (ha.hasStrictFDerivAt.hasFDerivAt.smul A.hasFDerivAt)
    rw [show fderiv ℝ F 0 = _ from h.fderiv]
    simp [hc]
    rfl
  obtain ⟨G, hg, hg0, hl, hr⟩ :=
    RotationBranch.local_solve hf h0 hd isCompactOperator_zero (by simp)
  have hi : AnalyticAt ℝ G (i 0) := by rw [map_zero]; exact hg
  refine ⟨fun x => q (G (i x)), (q.analyticAt _).comp (hi.comp (i.analyticAt _)),
    by simp [hg0], ?_, ?_⟩
  · have ht : Tendsto i (𝓝 0) (𝓝 0) := by simpa using i.continuous.tendsto 0
    filter_upwards [ht.eventually hr] with x hx
    let z := G (i x)
    change (z.1 - C z • 0, z.2 - C z • z.1.2) = (x, x.2) at hx
    have he : z.1 = x := by simpa using congrArg Prod.fst hx
    have hq : z.2 - C z • z.1.2 = x.2 := congrArg Prod.snd hx
    change z.2 = (1 + C (x, z.2)) • x.2
    rw [← he, Prod.mk.eta, add_smul, one_smul]
    rw [← he] at hq
    exact sub_eq_iff_eq_add.mp hq
  · filter_upwards [hl] with z hz
    intro h
    have he : F z = i z.1 := by
      change (z.1 - C z • 0, z.2 - C z • z.1.2) = (z.1, z.1.2)
      rw [add_smul, one_smul] at h
      exact Prod.ext (by simp) (sub_eq_iff_eq_add.mpr h)
    rw [he] at hz
    exact congrArg q hz.symm

def exponent (a : ℕ) := ((a : ℝ) + 1) / a

theorem powers {a : ℕ} (ha : 0 < a) {M m : ℝ} (hM : 0 < M) (hm : 0 < m) :
    ∃ s : ℝ, 0 < s ∧ s ^ a * m = M ∧
      s ^ (a + 1) * m ^ exponent a = M ^ exponent a := by
  have h : (0 : ℝ) < a := by exact_mod_cast ha
  let s := (M / m) ^ (1 / (a : ℝ))
  have hs : 0 < s := by unfold s; positivity
  have he : s ^ a = M / m := by
    unfold s
    rw [← Real.rpow_mul_natCast (by positivity), one_div, inv_mul_cancel₀ h.ne', Real.rpow_one]
  refine ⟨s, hs, (eq_div_iff hm.ne').mp he, ?_⟩
  rw [← eq_div_iff (by positivity : m ^ exponent a ≠ 0), ← Real.div_rpow hM.le hm.le,
    ← he, ← Real.rpow_natCast_mul hs.le, show (a : ℝ) * exponent a = ↑(a + 1 : ℕ) by
      unfold exponent; push_cast; field_simp, Real.rpow_natCast]

theorem recover {a : ℕ} {M m s : ℝ} (hM : 0 < M)
    (hm : s ^ a * m = M) (hj : s ^ (a + 1) * m ^ exponent a = M ^ exponent a)
    (Q J : ℝ) :
    s ^ a * (m * (Q / M)) = Q ∧
    s ^ (a + 1) * (m ^ exponent a * (J / M ^ exponent a)) = J := by
  rw [← mul_assoc, hm, ← mul_assoc, hj]
  constructor <;> field_simp

end RotationMassControl
