module

public import LeanSmallProblems.CHSH.RankThree

/-!
# Reducing all real three-dimensional blocks to at most one high-rank block

We optimize at fixed individual traces. A radial argument then removes
the strict trace margin, without assuming regularity of the extreme points.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open LinearMap Module
namespace CHSH.Quantum.Rank

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {I : Type*} [Fintype I]

abbrev Family (I E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  I → E →L[ℝ] E

def forget : Family I E ≃ₗ[ℝ] (I → EndR E) :=
  LinearEquiv.piCongrRight fun _ => LinearMap.toContinuousLinearMap.symm

omit [FiniteDimensional ℝ E] in
lemma closedPositive {X : Type*} [TopologicalSpace X] (f : X → EndR E)
    (hf : ∀ x, Continuous (fun y => f y x)) : IsClosed {y | (f y).IsPositive} := by
  simp only [isPositive_iff, IsSymmetric, Set.ofPred_and, Set.ofPred_forall]
  exact IsClosed.inter
    (isClosed_iInter fun x => isClosed_iInter fun z =>
      isClosed_eq ((hf x).inner continuous_const) (continuous_const.inner (hf z)))
    (isClosed_iInter fun x => isClosed_le continuous_const ((hf x).inner continuous_const))

lemma closedSlice (τ : I → ℝ) :
    IsClosed {F : Family I E | forget F ∈ slice τ} := by
  have ev (i : I) (x : E) : Continuous (fun F : Family I E => (forget F i) x) :=
    (continuous_apply i).clm_apply continuous_const
  have tr (i : I) : Continuous (fun F : Family I E => trace ℝ E (forget F i)) :=
    ((trace ℝ E).comp ((LinearMap.proj i).comp
      (forget : Family I E ≃ₗ[ℝ] _).toLinearMap)).continuous_of_finiteDimensional
  change IsClosed {F : Family I E | (∀ i, (forget F i).IsPositive) ∧
    (∀ i, trace ℝ E (forget F i) = τ i) ∧ (slack (forget F)).IsPositive}
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun i => closedPositive _ (ev i))
    (IsClosed.inter (isClosed_iInter fun i => isClosed_eq (tr i) continuous_const)
      (closedPositive (fun F : Family I E => slack (forget F)) ?_))
  intro x
  simp only [slack, LinearMap.sub_apply, LinearMap.sum_apply]
  exact continuous_const.sub (continuous_finsetSum _ fun i _ => ev i x)

omit [FiniteDimensional ℝ E] in
lemma contract {τ : I → ℝ} {M : I → EndR E} (hm : M ∈ slice τ) (i : I) (x : E) :
    ‖M i x‖ ≤ ‖x‖ := by
  have le (y : E) : ⟪M i y, y⟫ ≤ ⟪y, y⟫ := by
    have h := hm.2.2.inner_nonneg_left y
    rw [slack, LinearMap.sub_apply, id_apply, LinearMap.sum_apply, inner_sub_left, sum_inner] at h
    exact le_trans (Finset.single_le_sum (f := fun j => ⟪M j y, y⟫)
      (fun j _ => (hm.1 j).inner_nonneg_left y) (Finset.mem_univ i)) (sub_nonneg.mp h)
  have h := (hm.1 i).inner_nonneg_left (x - M i x)
  have eq : ⟪M i (M i x), x⟫ = ⟪M i x, M i x⟫ := (hm.1 i).1 _ _
  simp only [map_sub, inner_sub_left, inner_sub_right, eq] at h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  linarith only [h, le (M i x), le x]

theorem compactSlice (τ : I → ℝ) :
    IsCompact {F : Family I E | forget F ∈ slice τ} := by
  let := FiniteDimensional.proper_real (Family I E)
  apply (isCompact_closedBall (0 : Family I E) 1).of_isClosed_subset (closedSlice τ)
  intro F hF
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  apply (F i).opNorm_le_bound zero_le_one
  intro x
  rw [one_mul]
  exact contract hF i x

/-- Lift an extreme maximizer from the compact normed model. -/
theorem maximize {τ : I → ℝ} {M : I → EndR E} (hm : M ∈ slice τ)
    (L : (I → EndR E) →ₗ[ℝ] ℝ) :
    ∃ Y ∈ (slice τ).extremePoints ℝ, L M ≤ L Y := by
  let e : Family I E ≃ₗ[ℝ] (I → EndR E) := forget
  let f := L.comp e.toLinearMap
  have fc := f.continuous_of_finiteDimensional
  have h0 : e (e.symm M) ∈ slice τ := by rw [e.apply_symm_apply]; exact hm
  obtain ⟨w, hw, maxw⟩ := (compactSlice (E := E) τ).exists_isMaxOn ⟨_, h0⟩ fc.continuousOn
  let K := {z : Family I E | e z ∈ slice τ} ∩ {z | f z = f w}
  have hK : IsCompact K := (compactSlice τ).inter_right (isClosed_eq fc continuous_const)
  obtain ⟨y, hy⟩ := hK.extremePoints_nonempty ⟨w, hw, rfl⟩
  obtain ⟨hy', ex⟩ := mem_extremePoints_iff_left.mp hy
  refine ⟨e y, mem_extremePoints_iff_left.mpr ⟨hy'.1, ?_⟩, ?_⟩
  · rintro u hu v hv ⟨a, b, ha, hb, hab, he⟩
    have eu : e (e.symm u) ∈ slice τ := by simpa using hu
    have ev : e (e.symm v) ∈ slice τ := by simpa using hv
    have he' : a • e.symm u + b • e.symm v = y := by
      rw [← map_smul, ← map_smul, ← map_add, he, e.symm_apply_apply]
    have eq := congrArg f he'
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hy'.2] at eq
    have h₁ := mul_le_mul_of_nonneg_left (maxw eu) ha.le
    have h₂ := mul_le_mul_of_nonneg_left (maxw ev) hb.le
    have hx := congrArg (fun r => r * f w) hab
    have hfu : f (e.symm u) = f w := by
      apply mul_left_cancel₀ ha.ne'
      linarith only [h₁, h₂, eq, hx]
    have hfv : f (e.symm v) = f w := by
      apply mul_left_cancel₀ hb.ne'
      linarith only [h₁, h₂, eq, hx]
    have h := ex _ ⟨eu, hfu⟩ _ ⟨ev, hfv⟩ ⟨a, b, ha, hb, hab, he'⟩
    exact e.symm_apply_eq.mp h
  · change L M ≤ f y
    rw [hy'.2]
    have h := maxw h0
    change L (e (e.symm M)) ≤ f w at h
    rwa [e.apply_symm_apply] at h

omit [FiniteDimensional ℝ E] in
lemma scale_pos {A : EndR E} (ha : A.IsPositive) {t : ℝ} (ht : 0 ≤ t) :
    (t • A).IsPositive := by
  rw [isPositive_iff]
  refine ⟨IsSymmetric.smul (by simp) ha.1, fun z => ?_⟩
  rw [LinearMap.smul_apply, real_inner_smul_left]
  exact mul_nonneg ht (ha.inner_nonneg_left z)

omit [FiniteDimensional ℝ E] in
lemma scale_slice {τ : I → ℝ} {M : I → EndR E} (hm : M ∈ slice τ)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : t • M ∈ slice (t • τ) := by
  refine ⟨fun i => scale_pos (hm.1 i) ht, fun i => ?_, ?_⟩
  · simp only [Pi.smul_apply, map_smul, hm.2.1]
  have eq : slack (t • M) = t • slack M + (1 - t) • LinearMap.id := by
    simp only [slack, Pi.smul_apply, ← Finset.smul_sum]
    module
  rw [eq]
  have hid : (LinearMap.id : EndR E).IsPositive := by
    rw [isPositive_iff]
    exact ⟨fun _ _ => rfl, fun _ => real_inner_self_nonneg⟩
  exact (scale_pos hm.2.2 ht).add (scale_pos hid (sub_nonneg.mpr ht'))

/-- If a linear functional breaks the bound, so does a tuple with at most one
block of rank greater than one, including when the initial total trace is two. -/
theorem reduce (dim : finrank ℝ E = 3) (L : (I → EndR E) →ₗ[ℝ] ℝ)
    {τ : I → ℝ} {M : I → EndR E} (hm : M ∈ slice τ) (hc : ∀ i, τ i ≤ 1)
    (ht : ∑ i, τ i ≤ 2) (bad : 1 < L M) :
    ∃ (σ : I → ℝ) (Y : I → EndR E), Y ∈ slice σ ∧ (∀ i, σ i ≤ 1) ∧
      (∑ i, σ i < 2) ∧ (∀ i j, 2 ≤ finrank ℝ (range (Y i)) →
        2 ≤ finrank ℝ (range (Y j)) → i = j) ∧ 1 < L Y := by
  have lp : 0 < L M := by linarith
  let t := (1 + L M) / 2 / L M
  have tp : 0 < t := by unfold t; positivity
  have ts : t < 1 := (div_lt_iff₀ lp).mpr (by linarith)
  have gt : 1 < L (t • M) := by
    rw [map_smul, smul_eq_mul]
    unfold t
    rw [div_mul_cancel₀ _ lp.ne']
    linarith
  have tr : ∑ i, (t • τ) i < 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    linarith only [ts, mul_le_mul_of_nonneg_left ht tp.le]
  obtain ⟨Y, hy, le⟩ := maximize (scale_slice hm tp.le ts.le) L
  refine ⟨t • τ, Y, (mem_extremePoints_iff_left.mp hy).1, fun i => ?_, tr,
    extreme dim tr hy, gt.trans_le le⟩
  exact (mul_le_of_le_one_right tp.le (hc i)).trans ts.le

end CHSH.Quantum.Rank
