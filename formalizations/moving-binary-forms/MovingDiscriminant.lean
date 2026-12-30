module
public import MovingIntegralInputs
public import Mathlib.FieldTheory.PrimitiveElement

/-! A quantitative bound on the discriminant of a number field
from any rational basis consisting of algebraic integers of small height.
This does not assume that the supplied basis is an integral basis. -/

@[expose] public section
namespace OAI.NumberTheory.Vojta.Geometry

open Module Filter Finset Matrix NumberField OAI.NumberTheory.Transcendence.Arith

theorem norm_det_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (T : ℝ) (hT : 0 ≤ T)
    (hM : ∀ i j, ‖M i j‖ ≤ T) :
    ‖M.det‖ ≤ ((Fintype.card ι).factorial : ℝ) * T^(Fintype.card ι) := by
  classical
  rw [Matrix.det_apply]
  calc
    ‖∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ ≤
      ∑ σ : Equiv.Perm ι, ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, T^(Fintype.card ι) := by
      apply Finset.sum_le_sum
      intro σ _
      rw [Units.smul_def]
      have hs : ‖((Equiv.Perm.sign σ : ℤˣ) : ℤ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
      rw [norm_zsmul (𝕜 := ℂ),Complex.norm_intCast,← Int.norm_eq_abs,hs,one_mul,norm_prod]
      have hp : ∏ i : ι, ‖M (σ i) i‖ ≤ ∏ _i : ι, T :=
        Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hM (σ i) i)
      rw [Finset.prod_const,Finset.card_univ] at hp
      exact hp
    _ = _ := by simp [Fintype.card_perm,mul_comm]

theorem discr_le_basis_discr {K : Type} [Field K] [NumberField K]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K)
    (hb : ∀ i, IsIntegral ℤ (b i)) :
    |(NumberField.discr K : ℝ)| ≤ |(Algebra.discr ℚ b : ℝ)| := by
  classical
  let b₀ := NumberField.integralBasis K
  let e := Basis.indexEquiv b b₀
  let br := b.reindex e
  let P : Matrix (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) ℤ :=
    fun i j => (RingOfIntegers.basis K).repr ⟨br i, (mem_integralClosure_iff ℤ K).mpr (by simpa [br] using hb (e.symm i))⟩ j
  let PQ := P.map (algebraMap ℤ ℚ)
  have hP : (PQ.map (algebraMap ℚ K)) *ᵥ (b₀ : _ → K) = (br : _ → K) := by
    ext i
    simp only [mulVec, dotProduct, map_apply, PQ, P]
    simp only [← Algebra.smul_def]
    change ∑ j, (algebraMap ℤ ℚ) ((RingOfIntegers.basis K).repr ⟨br i, _⟩ j) • b₀ j = br i
    let bi : 𝓞 K := ⟨br i, (mem_integralClosure_iff ℤ K).mpr (by simpa [br] using hb (e.symm i))⟩
    change ∑ j, (algebraMap ℤ ℚ) ((RingOfIntegers.basis K).repr bi j) • b₀ j = br i
    simp only [← NumberField.integralBasis_repr_apply]
    exact b₀.sum_repr (algebraMap (𝓞 K) K bi)
  have h := Algebra.discr_of_matrix_mulVec (b₀ : _ → K) PQ
  rw [hP] at h
  have hbr : Algebra.discr ℚ br = Algebra.discr ℚ b := by
    unfold br
    rw [Basis.coe_reindex, Algebra.discr_reindex]
  rw [hbr, ← NumberField.coe_discr] at h
  have hdq : PQ.det = (P.det : ℚ) := by
    change ((algebraMap ℤ ℚ).mapMatrix P).det = _
    rw [← RingHom.map_det]
    rfl
  rw [hdq] at h
  have hdet : P.det ≠ 0 := by
    intro hz
    have hh := Algebra.discr_not_zero_of_basis ℚ b
    apply hh
    rw [h,hz]
    norm_num
  have hd : 1 ≤ |(P.det : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (Int.one_le_abs hdet)
  have hreal : (Algebra.discr ℚ b : ℝ) = (P.det : ℝ)^2 * (NumberField.discr K : ℝ) := by
    have hh := congrArg (algebraMap ℚ ℝ) h
    simpa [map_mul,map_pow,map_intCast,Algebra.algebraMap_eq_smul_one,Rat.smul_one_eq_cast] using hh
  rw [hreal,abs_mul,abs_pow]
  have hh : 1 ≤ |(P.det : ℝ)|^2 := one_le_pow₀ hd
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (abs_nonneg _)

theorem discr_log_le_height_basis {K : Type} [Field K] [NumberField K]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K)
    (hb : ∀ i, IsIntegral ℤ (b i)) (B : ℝ) (hB : 0 ≤ B)
    (hheight : ∀ i, height (b i) ≤ B) :
    Real.log |(NumberField.discr K : ℝ)| ≤
      2 * Real.log ((Fintype.card ι).factorial : ℝ) +
      2 * (Fintype.card ι : ℝ)^2 * B := by
  classical
  have hcard : Fintype.card ι = Module.finrank ℚ K := (Module.finrank_eq_card_basis b).symm
  let e : ι ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by rw [hcard,AlgHom.card])
  let M := Algebra.embeddingsMatrixReindex ℚ ℂ b e
  have hM : ∀ i j, ‖M i j‖ ≤ Real.exp ((Fintype.card ι : ℝ)*B) := by
    intro i j
    change ‖e j (b i)‖ ≤ _
    let v : Emb K := ⟨none,(e j).toRingHom⟩
    apply (v.abv_le (b i)).trans
    apply Real.exp_le_exp.mpr
    have hmin : (minpoly ℚ (b i)).natDegree ≤ Fintype.card ι := by
      rw [hcard]
      exact minpoly.natDegree_le _
    exact mul_le_mul (by exact_mod_cast hmin) (hheight i) (height_nonneg _) (by positivity)
  have hd := norm_det_bound M _ (by positivity) hM
  have heq := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e
  have hNorm : |(Algebra.discr ℚ b : ℝ)| = ‖M.det‖^2 := by
    have h := congrArg norm heq
    simpa [M,Complex.norm_ratCast, norm_pow,Algebra.algebraMap_eq_smul_one,Rat.smul_one_eq_cast] using h
  have h1 := discr_le_basis_discr b hb
  have h2 : |(NumberField.discr K : ℝ)| ≤
      (((Fintype.card ι).factorial : ℝ) * Real.exp ((Fintype.card ι : ℝ)*B)^(Fintype.card ι))^2 := by
    rw [hNorm] at h1
    exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) hd 2)
  have hpos : 0 < |(NumberField.discr K : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  have hl := Real.log_le_log hpos h2
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at hl
  convert hl using 1 <;> ring

#print axioms norm_det_bound
#print axioms discr_le_basis_discr
#print axioms discr_log_le_height_basis
end OAI.NumberTheory.Vojta.Geometry
