module
public import LeanSmallProblems.BlackHoles.RotationVectorBridge
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Far-field rigidity for fixed seed metrics

The asymptotic scalar equation supplies the first moment. The trace identity
bounds the sum of a squared transverse defect and the second moment surplus.
All sums use unnormalized weights, including zero weights.
-/
@[expose] public section
noncomputable section
namespace RotationSeedVariance
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {w t : ι → ℝ} {β s N : ℝ}

theorem variance_identity (hm : ∑ i, w i * t i = β * ∑ i, w i) :
    (∑ i, w i * t i ^ 2) - β ^ 2 * (∑ i, w i) = ∑ i, w i * (t i - β) ^ 2 := by
  calc
    _ = ∑ i, (w i * t i ^ 2 - 2 * β * (w i * t i) + β ^ 2 * w i) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hm]
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem zero_variance_iff (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * (t i - β) ^ 2) = 0 ↔ ∀ i, 0 < w i → t i = β := by
  constructor
  · intro h i hi
    have hi' := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hw j) (sq_nonneg (t j - β)))).mp h i (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hi').resolve_left hi.ne'))
  · intro ht
    apply Finset.sum_eq_zero
    intro i _
    rcases (hw i).eq_or_lt with hi | hi
    · rw [← hi, zero_mul]
    · simp [ht i hi]

/-- Exact equality case of the trace obstruction. No positive total mass is needed. -/
theorem trace_iff (hw : ∀ i, 0 ≤ w i) (hs : s ≠ 0)
    (hm : ∑ i, w i * t i = β * ∑ i, w i) :
    4 * N ^ 2 + 2 * s ^ 2 * ((∑ i, w i * t i ^ 2) - β ^ 2 * (∑ i, w i)) ≤ 0 ↔
      N = 0 ∧ ∀ i, 0 < w i → t i = β := by
  rw [variance_identity hm, ← zero_variance_iff hw]
  constructor
  · intro h
    have hv := Finset.sum_nonneg (s := Finset.univ)
      (fun i _ => mul_nonneg (hw i) (sq_nonneg (t i - β)))
    have hp : 0 < 2 * s ^ 2 := by positivity
    constructor
    · apply sq_eq_zero_iff.mp
      linarith only [h, mul_nonneg hp.le hv, sq_nonneg N]
    · apply (mul_eq_zero.mp _).resolve_left hp.ne'
      linarith only [h, mul_nonneg hp.le hv, sq_nonneg N]
  · rintro ⟨hn, hv⟩
    simp [hn, hv]

theorem moments_iff (hw : ∀ i, 0 ≤ w i) (hs : s ≠ 0) :
    ((∑ i, w i * t i) = β * (∑ i, w i) ∧
      4 * N ^ 2 + 2 * s ^ 2 * ((∑ i, w i * t i ^ 2) - β ^ 2 * (∑ i, w i)) ≤ 0) ↔
    N = 0 ∧ ∀ i, 0 < w i → t i = β := by
  constructor
  · exact fun ⟨hm, h⟩ => (trace_iff hw hs hm).mp h
  · intro h
    have hm : ∑ i, w i * t i = β * ∑ i, w i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rcases (hw i).eq_or_lt with hi | hi
      · rw [← hi, zero_mul, mul_zero]
      · rw [h.2 i hi, mul_comm]
    exact ⟨hm, (trace_iff hw hs hm).mpr h⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {α : ι → E} {e : E}

/-- The physical Gram matrix acts on squared charges, before dividing by their sum. -/
theorem active_gram (hv : ∑ j, w j • α j = (β * ∑ j, w j) • e)
    (ht : ∀ i, 0 < w i → ⟪α i, e⟫ = β) (i : ι) (hi : 0 < w i) :
    ∑ j, ⟪α i, α j⟫ * w j = β ^ 2 * ∑ j, w j := by
  calc
    _ = ⟪α i, ∑ j, w j • α j⟫ := by
      rw [inner_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_right, mul_comm]
    _ = _ := by rw [hv, real_inner_smul_right, ht i hi]; ring

theorem gram_of_trace (hw : ∀ i, 0 ≤ w i) (hs : s ≠ 0)
    (hm : ∑ i, w i * ⟪α i, e⟫ = β * ∑ i, w i)
    (h : 4 * ‖(∑ i, w i • α i) - (β * ∑ i, w i) • e‖ ^ 2 +
      2 * s ^ 2 * ((∑ i, w i * ⟪α i, e⟫ ^ 2) - β ^ 2 * (∑ i, w i)) ≤ 0) :
    ∀ i, 0 < w i → ∑ j, ⟪α i, α j⟫ * w j = β ^ 2 * ∑ j, w j := by
  obtain ⟨hn, ht⟩ := (trace_iff hw hs hm).mp h
  exact active_gram (sub_eq_zero.mp (norm_eq_zero.mp hn)) ht

/-- If the charged seed has nonzero coupling, its active Gram equations
also construct a unit scalar direction satisfying the two moment conditions. -/
theorem gram_iff_unit_moments (hw : ∀ i, 0 ≤ w i) (hs : s ≠ 0)
    (hb : β ≠ 0) (htot : (∑ j, w j) ≠ 0) :
    (∀ i, 0 < w i → ∑ j, ⟪α i, α j⟫ * w j = β ^ 2 * ∑ j, w j) ↔
    ∃ e : E, ‖e‖ = 1 ∧ (∑ i, w i * ⟪α i, e⟫ = β * ∑ i, w i) ∧
      4 * ‖(∑ i, w i • α i) - (β * ∑ i, w i) • e‖ ^ 2 +
      2 * s ^ 2 * ((∑ i, w i * ⟪α i, e⟫ ^ 2) - β ^ 2 * (∑ i, w i)) ≤ 0 := by
  constructor
  · intro hG
    let V := ∑ i, w i • α i
    let c := β * ∑ i, w i
    let e := c⁻¹ • V
    have hc : c ≠ 0 := mul_ne_zero hb htot
    have he : V = c • e := by
      rw [show e = c⁻¹ • V from rfl, smul_smul, mul_inv_cancel₀ hc, one_smul]
    have ha : ∀ i, 0 < w i → ⟪α i, e⟫ = β := by
      intro i hi
      have hi' : ⟪α i, V⟫ = β ^ 2 * ∑ j, w j := by
        unfold V
        rw [inner_sum, ← hG i hi]
        exact Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_right, mul_comm]
      unfold e
      rw [real_inner_smul_right, hi']
      unfold c
      field_simp
    have hm := (moments_iff (N := ‖V - c • e‖) hw hs).mpr
      ⟨norm_eq_zero.mpr (sub_eq_zero.mpr he), ha⟩
    refine ⟨e, ?_, hm⟩
    have hce : ⟪V, e⟫ = c := by
      unfold V
      rw [sum_inner]
      simp only [real_inner_smul_left]
      exact hm.1
    rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq] at hce
    have hsquare : ‖e‖ ^ 2 = 1 :=
      mul_left_cancel₀ hc (hce.trans (mul_one c).symm)
    nlinarith [norm_nonneg e]
  · rintro ⟨e, _, hm, h⟩
    exact gram_of_trace hw hs hm h

end RotationSeedVariance
