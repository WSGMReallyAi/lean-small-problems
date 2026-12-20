module
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FieldSimp

/-! # Full degree activity interpolation on a finite set of positive degrees
The chart uses powers of two as its centre. One label copy per degree suffices.
This result does not require a seed at which any moment vanishes. -/

@[expose] public section
noncomputable section
namespace HomPowerChart
open Filter Topology Finset Matrix
variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℝ

def moments (d : Fin n → ℕ) (x : Vec n) : Vec n := fun i => ∑ j, x j ^ d i
def jac (d : Fin n → ℕ) (x : Vec n) : Vec n →L[ℝ] Vec n :=
  ContinuousLinearMap.pi fun i => ∑ j : Fin n,
    (d i • x j ^ (d i - 1)) • (ContinuousLinearMap.proj j : Vec n →L[ℝ] ℝ)

theorem derivative (d : Fin n → ℕ) (x : Vec n) :
    HasStrictFDerivAt (moments d) (jac d x) x := by
  apply hasStrictFDerivAt_pi.mpr
  intro i
  exact HasStrictFDerivAt.fun_sum fun j _ =>
    (ContinuousLinearMap.proj j : Vec n →L[ℝ] ℝ).hasStrictFDerivAt.pow (d i)

def seed (n : ℕ) : Vec n := fun j => 2 ^ j.val
def nodes (d : Fin n → ℕ) : Vec n := fun i => 2 ^ (d i - 1)

theorem jac_formula (d : Fin n → ℕ) (x : Vec n) (i : Fin n) :
    jac d (seed n) x i = d i * (vandermonde (nodes d) *ᵥ x) i := by
  simp only [jac, ContinuousLinearMap.pi_apply, sum_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    nsmul_eq_mul, seed, mulVec, dotProduct, vandermonde_apply, nodes, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← pow_mul,← pow_mul, Nat.mul_comm j.val,mul_assoc]

theorem onto {d : Fin n → ℕ} (inj : Function.Injective d) (pos : ∀ i, 0 < d i) :
    Function.Surjective (jac d (seed n)) := by
  have ne : Function.Injective (nodes d) := by
    intro i j eq
    have h : d i - 1 = d j - 1 :=
      (pow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).injective eq
    apply inj
    have := pos i
    have := pos j
    omega
  let A := vandermonde (nodes d)
  have ha : IsUnit A.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr ne)
  intro y
  let z : Vec n := fun i => y i / d i
  refine ⟨A⁻¹ *ᵥ z, ?_⟩
  funext i
  rw [jac_formula, mulVec_mulVec, mul_nonsing_inv A ha, one_mulVec]
  exact mul_div_cancel₀ _ (by exact_mod_cast (pos i).ne')

theorem neighbourhood {d : Fin n → ℕ} (inj : Function.Injective d) (pos : ∀ i, 0 < d i) :
    Set.range (moments d) ∈ 𝓝 (moments d (seed n)) := by
  have h := (derivative d (seed n)).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr (onto inj pos))
  rw [← h]
  exact mem_map.mpr (by simp)

open Polynomial

/-- Polynomial identities on sums of powers extend to arbitrary prescribed
values, even if the latter are not themselves in the real image. -/
theorem interpolation {d : Fin n → ℕ} (inj : Function.Injective d) (pos : ∀ i, 0 < d i)
    (F : Vec n → ℝ)
    (line : ∀ a v : Vec n, ∃ p : ℝ[X], ∀ t : ℝ, p.eval t = F (a + t • v))
    (van : ∀ z, F (moments d z) = 0) (y : Vec n) : F y = 0 := by
  let a := moments d (seed n)
  obtain ⟨p,hp⟩ := line a (y - a)
  have h : Continuous (fun t : ℝ => a + t • (y - a)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 := h.continuousAt (x := 0)
  have tn : Tendsto (fun t : ℝ => a + t • (y - a)) (𝓝 0) (𝓝 a) := by
    simpa using h0.tendsto
  have hz : p = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply (infinite_of_mem_nhds 0 (tn (neighbourhood inj pos))).mono
    intro t ht
    obtain ⟨z,hz⟩ := ht
    change p.eval t = 0
    change moments d z = a + t • (y - a) at hz
    rw [hp, ← hz,van]
  simpa [hz] using (hp 1).symm

/-- Application to weighted colourings. The degree index at each vertex
is arbitrary and the coefficients need not have one sign. -/
theorem transfer {d : Fin n → ℕ} (inj : Function.Injective d) (pos : ∀ i, 0 < d i)
    {E V : Type*} (s : Finset E) (v : E → Finset V)
    (idx : E → V → Fin n) (c : E → ℝ)
    (van : ∀ z, ∑ e ∈ s, c e * ∏ j ∈ v e, moments d z (idx e j) = 0)
    (y : Vec n) : ∑ e ∈ s, c e * ∏ j ∈ v e, y (idx e j) = 0 := by
  refine interpolation inj pos (fun a => ∑ e ∈ s, c e * ∏ j ∈ v e, a (idx e j)) ?_ van y
  intro a b
  refine ⟨∑ e ∈ s, C (c e) * ∏ j ∈ v e, (C (a (idx e j)) + X * C (b (idx e j))), ?_⟩
  intro t
  simp only [eval_finsetSum, eval_prod,eval_add, eval_mul,eval_X,eval_C,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]


/-- Each colour has its own independent vector of copies. -/
theorem simultaneous {d : Fin n → ℕ} (inj : Function.Injective d) (pos : ∀ i, 0 < d i)
    {I : Type*} [Finite I] (F : (I → Vec n) → ℝ) [DecidableEq I]
    (line : ∀ f i a b, ∃ p : ℝ[X], ∀ t : ℝ,
      p.eval t = F (Function.update f i (a + t • b)))
    (van : ∀ z : I → Vec n, F (fun i => moments d (z i)) = 0)
    (y : I → Vec n) : F y = 0 := by
  let _ := Fintype.ofFinite I
  have go (s : Finset I) (z : I → Vec n) :
      F (fun i => if i ∈ s then y i else moments d (z i)) = 0 := by
    induction s using Finset.induction_on generalizing z with
    | empty => simpa using van z
    | @insert i s hi ih =>
      let f := fun j => if j ∈ s then y j else moments d (z j)
      have localVan (x : Vec n) : F (Function.update f i (moments d x)) = 0 := by
        convert ih (Function.update z i x) using 2
        funext j
        by_cases h : j = i
        · subst j; simp [hi]
        · simp [Function.update_of_ne h,f]
      have eq : (fun j => if j ∈ insert i s then y j else moments d (z j)) =
          Function.update f i (y i) := by
        funext j
        by_cases h : j = i
        · subst j; simp
        · simp [h,f]
      rw [eq]
      exact interpolation inj pos (fun u => F (Function.update f i u)) (line f i) localVan _
  simpa using go univ y

end HomPowerChart
