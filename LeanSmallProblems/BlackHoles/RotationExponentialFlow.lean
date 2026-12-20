module
public import LeanSmallProblems.BlackHoles.RotationGlobalInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Global solvability of the exponential weak equation with arbitrary linear forms -/
@[expose] public section
noncomputable section
namespace RotationExponentialFlow
open RotationGlobalInverse MeasureTheory
open scoped RealInnerProductSpace

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure Ω} {L : Ω → H →ₗ[ℝ] ℝ} {F : H → H}

/-- The weak equation is the identity plus the Riesz representative of an integral. -/
structure Weak (μ : Measure Ω) (L : Ω → H →ₗ[ℝ] ℝ) (F : H → H) : Prop where
  finite : ∀ u v, Integrable (fun w => Real.exp (L w u) * L w v) μ
  action : ∀ u v, ⟪F u - u,v⟫ = ∫ w, Real.exp (L w u) * L w v ∂μ

theorem monotone_exp (x y : ℝ) : 0 ≤ (Real.exp x - Real.exp y) * (x - y) := by
  rcases le_total x y with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr h))
      (sub_nonpos.mpr h)
  · exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)) (sub_nonneg.mpr h)

theorem coercive (h : Weak μ L F) (x y : H) :
    ‖x - y‖ ^ 2 ≤ ⟪F x - F y,x - y⟫ := by
  have hd : 0 ≤ ⟪(F x - x) - (F y - y),x - y⟫ := by
    rw [inner_sub_left, h.action, h.action, ← integral_sub (h.finite x _) (h.finite y _)]
    apply integral_nonneg
    intro w
    simp only [Pi.zero_apply, ← sub_mul, map_sub]
    exact monotone_exp _ _
  rw [show F x - F y = x - y + ((F x - x) - (F y - y)) by abel, inner_add_left,
    real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_right hd

theorem expands (h : Weak μ L F) : Expands F := by
  intro x y
  have hb := (coercive h x y).trans
    ((le_abs_self _).trans (abs_real_inner_le_norm (F x - F y) (x - y)))
  by_cases he : x = y
  · simp [he]
  rw [sq] at hb
  exact le_of_mul_le_mul_right hb (norm_pos_iff.mpr (sub_ne_zero.mpr he))

theorem residual (h : Weak μ L F) {x : H} (hx : F x = 0) (y : H) :
    ‖y - x‖ ≤ ‖F y‖ := by
  simpa only [hx,sub_zero] using expands h y x

theorem exp_lower (t : ℝ) : -1 ≤ Real.exp t * t := by
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
  rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos t).ne'] at hh
  linarith [Real.exp_pos t]

theorem energy_bound [IsFiniteMeasure μ] (h : Weak μ L F) {x : H} (hx : F x = 0) :
    ‖x‖ ^ 2 ≤ μ.real Set.univ := by
  have hb := integral_mono (integrable_const (-1 : ℝ)) (h.finite x x)
    (fun w => exp_lower (L w x))
  rw [← h.action, hx, zero_sub, inner_neg_left, real_inner_self_eq_norm_sq, integral_const,
    smul_eq_mul] at hb
  linarith

variable [CompleteSpace H]

theorem solve (h : Weak μ L F) (ha : ∀ x, AnalyticAt ℝ F x)
    (hk : ∀ x, IsCompactOperator ((1 : H →L[ℝ] H) - fderiv ℝ F x)) :
    ∃! x, ∀ v : H, ⟪x,v⟫ + (∫ w, Real.exp (L w x) * L w v ∂μ) = 0 := by
  obtain ⟨G,_,hr,_,_⟩ := global_inverse (expands h) ha hk
  have he (x v : H) : ⟪x,v⟫ + (∫ w, Real.exp (L w x) * L w v ∂μ) = ⟪F x,v⟫ := by
    rw [← h.action, inner_sub_left]
    ring
  refine ⟨G 0, fun v => by rw [he, hr 0, inner_zero_left], ?_⟩
  intro x hx
  apply injective (expands h)
  rw [hr 0]
  exact inner_self_eq_zero.mp ((he x (F x)).symm.trans (hx _))

end RotationExponentialFlow
