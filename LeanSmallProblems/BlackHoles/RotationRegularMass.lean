module
public import LeanSmallProblems.BlackHoles.RotationGlobalInverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.MeanValue

/-! # From a global static curve to analytic rotating neighborhoods at generic mass -/
@[expose] public section
noncomputable section
namespace RotationRegularMass
open Set Filter Topology RotationExceptions RotationBridge RotationConvergence

open scoped RealInnerProductSpace

/-- First integral on the entire radial half-line. Absorb the common coefficient
and the squared charges into the weights. At zero take the smooth ODE extension. -/
theorem conserved {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : ι → H) (w : ι → ℝ) (Y P : ℝ → H)
    (hy : ∀ s, 0 ≤ s → HasDerivAt Y (P s) s)
    (hp : ∀ s, 0 ≤ s → HasDerivAt P
      (∑ i, (w i * Real.exp ⟪A i, Y s⟫) • A i) s)
    (s : ℝ) (hs : 0 ≤ s) :
    ‖P s‖ ^ 2 - 2 * (∑ i, w i * Real.exp ⟪A i, Y s⟫) =
    ‖P 0‖ ^ 2 - 2 * (∑ i, w i * Real.exp ⟪A i, Y 0⟫) := by
  let E := fun t => ‖P t‖ ^ 2 - 2 * (∑ i, w i * Real.exp ⟪A i, Y t⟫)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt E 0 t := by
    have hv : HasDerivAt (fun u => ∑ i, w i * Real.exp ⟪A i, Y u⟫)
        (∑ i, (w i * Real.exp ⟪A i, Y t⟫) * ⟪A i,P t⟫) t := by
      apply HasDerivAt.fun_sum
      intro i _
      have h := (hasDerivAt_const t (A i)).inner ℝ (hy t ht)
      simpa only [inner_zero_left, add_zero, mul_assoc] using h.exp.const_mul (w i)
    have h := ((hp t ht).inner ℝ (hp t ht)).sub (hv.const_mul 2)
    rw [real_inner_comm _ (P t)] at h
    simp only [sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq,
      ← two_mul, sub_self] at h
    exact h
  exact constant_of_has_deriv_right_zero (f := E)
    (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ht.1).hasDerivWithinAt) s ⟨hs,le_rfl⟩

/-- The static first integral evaluated at the two ends of the radial cylinder. -/
theorem mass_identity {c h d q z : ℝ} (hc : 0 < c)
    (he : (h + d) ^ 2 / c + z - 4 * q = h ^ 2 / c) :
    (h + d) ^ 2 + c * z = h ^ 2 + 4 * c * q := by
  field_simp at he
  linarith

theorem crossing {m : ℝ → ℝ} (hc : Continuous m) (h0 : 0 < m 0)
    {B T : ℝ} (ht : 0 < T) (hh : m T < B * T) :
    ∀ M : ℝ, B ≤ M → ∃ t ∈ Icc 0 T, 0 < t ∧ m t = M * t := by
  intro M hM
  let f := fun t => M * t - m t
  have hl : f 0 < 0 := by simp [f,h0]
  have hg : 0 < f T := sub_pos.mpr (hh.trans_le (mul_le_mul_of_nonneg_right hM ht.le))
  have hf : Continuous f := (continuous_const.mul continuous_id).sub hc
  obtain ⟨t,ht',hz⟩ := intermediate_value_Icc ht.le hf.continuousOn
    (show (0:ℝ) ∈ Icc (f 0) (f T) from ⟨hl.le,hg.le⟩)
  exact ⟨t,ht',lt_of_le_of_ne ht'.1 (by rintro rfl; linarith), (sub_eq_zero.mp hz).symm⟩

theorem cutoff {m : ℝ → ℝ} {K B : ℝ} (hb : 0 < B) (hk : K < B ^ 2)
    (h : ∀ t : ℝ, 0 < t → m t ^ 2 ≤ 1 + K * t ^ 2) :
    ∃ T : ℝ, 0 < T ∧ m T < B * T := by
  let d := B ^ 2 - K
  have hd : 0 < d := sub_pos.mpr hk
  let T := 1 + 1 / d
  have ht : 0 < T := by unfold T; positivity
  have h1 : 1 < T := by unfold T; linarith [one_div_pos.mpr hd]
  have h2 : 1 < d * T := by unfold T; rw [mul_add, mul_one, mul_one_div_cancel hd.ne']; linarith
  have h3 : 1 < d * T ^ 2 := h2.trans_le (mul_le_mul_of_nonneg_left (by nlinarith) hd.le)
  refine ⟨T,ht,?_⟩
  unfold d at h3
  have hh : m T ^ 2 < (B*T) ^ 2 := by linarith [h T ht]
  exact (le_abs_self (m T)).trans_lt ((sq_lt_sq.mp hh).trans_eq (abs_of_pos (by positivity)))

variable {X Y U V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The augmented field equations and the gauge equation may fail at different points.
Both sets are removed before projecting from the charge ray to physical mass. -/
theorem continuation {F : ℝ → X → Y} (x : ℝ → X) (G : ℝ → U →L[ℝ] V)
    (ha : ∀ t, AnalyticAt ℝ (F t) (x t))
    (hc : ∀ t, ∃ L : X ≃L[ℝ] Y, IsCompactOperator
      (L.toContinuousLinearMap - fderiv ℝ (F t) (x t)))
    (hf : Bordered (fun t => fderiv ℝ (F t) (x t))) (hg : Bordered G)
    (hf0 : Good (fderiv ℝ (F 0) (x 0))) (hg0 : Good (G 0))
    {m : ℝ → ℝ} (hm : Continuous m) (h0 : 0 < m 0)
    {B T : ℝ} (ht : 0 < T) (hh : m T < B * T) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ M : ℝ, B ≤ M → M ∉ E →
      ∃ t ∈ Icc 0 T, 0 < t ∧ m t = M * t ∧ Good (G t) ∧
        ∃ g : Y → X, AnalyticAt ℝ g (F t (x t)) ∧ g (F t (x t)) = x t ∧
          (∀ᶠ z in 𝓝 (x t), g (F t z) = z) ∧ (∀ᶠ y in 𝓝 (F t (x t)), F t (g y) = y) := by
  let A := fun t => fderiv ℝ (F t) (x t)
  let D := {t ∈ Icc 0 T | ¬Good (A t)} ∪ {t ∈ Icc 0 T | ¬Good (G t)}
  have hd : D.Finite := (finite_bad hf hf0 isCompact_Icc).union
    (finite_bad hg hg0 isCompact_Icc)
  refine ⟨_,hd.image (fun t => m t / t),?_⟩
  intro M hM hE
  obtain ⟨t,hi,hp,he⟩ := crossing hm h0 ht hh M hM
  have hn : t ∉ D := fun h => hE ⟨t,h,(div_eq_iff hp.ne').mpr he⟩
  have hA : Good (A t) := by
    by_contra h
    exact hn (Or.inl ⟨hi,h⟩)
  have hG : Good (G t) := by
    by_contra h
    exact hn (Or.inr ⟨hi,h⟩)
  obtain ⟨L,hL⟩ := hc t
  exact ⟨t,hi,hp,he,hG,inverse ⟨ha t,linear_inverse _ L hL hA⟩⟩

end RotationRegularMass
