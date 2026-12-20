module
public import LeanSmallProblems.HomPolynomials.PowerChart

/-! # Simultaneous interpolation of independent homogeneous component functions
The degrees may repeat. A number of summands equal to the dimension suffices. -/

@[expose] public section
noncomputable section
namespace HomAtoms
open Filter Topology Matrix Finset HomPowerChart
variable {n : ℕ} {Ω : Type*}

theorem seeds (f : Ω → Vec n)
    (ind : ∀ c : Vec n, (∀ x, ∑ i, c i * f x i = 0) → ∀ i, c i = 0) :
    ∃ x : Fin n → Ω, IsUnit (Matrix.of (fun i j => f (x j) i)).det := by
  classical
  have full : Submodule.span ℝ (Set.range f) = ⊤ := by
    by_contra h
    obtain ⟨g,hg,sub⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
    let b := Pi.basisFun ℝ (Fin n)
    have formula (x : Vec n) : (∑ i, g (b i) * x i) = g x := by
      have e := congrArg g (b.sum_repr x)
      rw [map_sum] at e
      simpa only [map_smul,smul_eq_mul,b,Pi.basisFun_repr,mul_comm] using e
    have hz := ind (fun i => g (b i)) (fun x => by
      rw [formula]
      exact sub (Submodule.subset_span (Set.mem_range_self x)))
    apply hg
    apply LinearMap.ext
    intro x
    rw [← formula]
    simp [hz]
  obtain ⟨ι,a,_,sp,li⟩ := exists_linearIndependent' ℝ f
  let b := Module.Basis.mk li (by rw [sp,full])
  let _ : Fintype ι := FiniteDimensional.fintypeBasisIndex b
  have hc : Fintype.card (Fin n) = Fintype.card ι := by
    simpa [Vec] using Module.finrank_eq_card_basis b
  let e := Fintype.equivOfCardEq hc
  refine ⟨a ∘ e,?_⟩
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_col_iff_isUnit]
  exact li.comp e e.injective

def chart (M : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℕ) (x : Vec n) : Vec n :=
  fun i => ∑ j, M i j * x j ^ d i

def diff (M : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℕ) : Vec n →L[ℝ] Vec n :=
  ContinuousLinearMap.pi fun i => ∑ j, M i j • ((d i • (1:ℝ) ^ (d i - 1)) •
    (ContinuousLinearMap.proj j : Vec n →L[ℝ] ℝ))

theorem near (M : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℕ)
    (hm : IsUnit M.det) (pos : ∀ i, 0 < d i) :
    Set.range (chart M d) ∈ 𝓝 (chart M d 1) := by
  have der : HasStrictFDerivAt (chart M d) (diff M d) 1 := by
    apply hasStrictFDerivAt_pi.mpr
    intro i
    exact HasStrictFDerivAt.fun_sum fun j _ =>
      (((ContinuousLinearMap.proj j : Vec n →L[ℝ] ℝ).hasStrictFDerivAt
        (x := (1 : Vec n))).pow (d i)).const_mul (M i j)
  have formula (x : Vec n) (i : Fin n) : diff M d x i = d i * (M *ᵥ x) i := by
    simp only [diff, ContinuousLinearMap.pi_apply, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, nsmul_eq_mul, mulVec, dotProduct,
      one_pow,mul_one,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have onto : Function.Surjective (diff M d) := by
    intro y
    let z : Vec n := fun i => y i / d i
    refine ⟨M⁻¹ *ᵥ z,?_⟩
    funext i
    rw [formula,mulVec_mulVec,mul_nonsing_inv M hm,one_mulVec]
    exact mul_div_cancel₀ _ (by exact_mod_cast (pos i).ne')
  rw [← der.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr onto)]
  exact mem_map.mpr (by simp)

open Polynomial

theorem transfer {d : Fin n → ℕ} (pos : ∀ i, 0 < d i) (f : Ω → Vec n)
    (ind : ∀ c : Vec n, (∀ x, ∑ i, c i * f x i = 0) → ∀ i, c i = 0)
    (scale : ∀ (x : Ω) (t : ℝ), ∃ z, ∀ i, f z i = f x i * t ^ d i)
    {E V : Type*} (s : Finset E) (v : E → Finset V)
    (idx : E → V → Fin n) (c : E → ℝ)
    (van : ∀ x : Fin n → Ω, ∑ e ∈ s, c e * ∏ j ∈ v e, ∑ k, f (x k) (idx e j) = 0)
    (y : Vec n) : ∑ e ∈ s, c e * ∏ j ∈ v e, y (idx e j) = 0 := by
  obtain ⟨x,hm⟩ := seeds f ind
  let M := Matrix.of (fun i j => f (x j) i)
  let F : Vec n → ℝ := fun z => ∑ e ∈ s, c e * ∏ j ∈ v e, z (idx e j)
  have zero (z) : F (chart M d z) = 0 := by
    choose u hu using fun k => scale (x k) (z k)
    simpa only [F,chart,M,Matrix.of_apply,hu] using van u
  let a := chart M d 1
  let p : ℝ[X] := ∑ e ∈ s, C (c e) * ∏ j ∈ v e,
    (C (a (idx e j)) + X * C ((y - a) (idx e j)))
  have hp (t : ℝ) : p.eval t = F (a + t • (y - a)) := by
    simp only [F,p,eval_finsetSum, eval_prod,eval_add, eval_mul,eval_X,eval_C,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have h : Continuous (fun t : ℝ => a + t • (y - a)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have tn : Tendsto (fun t : ℝ => a + t • (y - a)) (𝓝 0) (𝓝 a) := by
    simpa using (h.continuousAt (x := 0)).tendsto
  have hz : p = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply (infinite_of_mem_nhds 0 (tn (near M d hm pos))).mono
    intro t ht
    obtain ⟨z,hz⟩ := ht
    change p.eval t = 0
    change chart M d z = a + t • (y - a) at hz
    rw [hp, ← hz,zero]
  simpa [hz,F] using (hp 1).symm

end HomAtoms
