module

public import OAI.NumberTheory.Transcendence.Fields.Kaehler
public import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Basic
public import Mathlib.LinearAlgebra.Determinant

/-! Exact moving-root Jacobian calculation. In a differential basis whose
last vector is dx and whose other vectors are dlog of the small roots,
replacing the last vector by dlog(x-beta) has determinant 1/(x-beta),
provided beta is algebraic over the other basis generators. -/

@[expose] public section
namespace OAI.NumberTheory.Vojta.Geometry

open Module Polynomial KaehlerDifferential
open OAI.NumberTheory.Transcendence.Fields

theorem basis_det_update (K V I : Type*) [Field K] [AddCommGroup V] [Module K V]
    [Fintype I] [DecidableEq I] (b : Basis I K V) (j : I) (w : V) :
    b.det (Function.update b j w) = b.repr w j := by
  rw [b.det_apply, b.toMatrix_update, b.toMatrix_self]
  have he : (b.repr w : I → K) = fun k => ∑ i, (b.repr w i) • (1 : Matrix I I K) k i := by
    funext k
    simp [Matrix.one_apply, smul_eq_mul, mul_ite]
  rw [he, Matrix.det_updateCol_sum, Matrix.det_one, smul_eq_mul, mul_one]
  exact congrFun he j

theorem moving_dlog_det {F K I : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype I] [DecidableEq I] (b : Basis I K Ω[K⁄F]) (j : I) (x beta : K)
    (hb : b j = D F K x) (hbeta : b.repr (D F K beta) j = 0) :
    b.det (Function.update b j (dlog F (x-beta))) = (x-beta)⁻¹ := by
  rw [basis_det_update, dlog, map_sub, map_smul, Finsupp.smul_apply, map_sub, Finsupp.sub_apply,
    ← hb, b.repr_self_apply, if_pos rfl, hbeta, sub_zero, smul_eq_mul, mul_one]

/-- Construct the correct differential basis from any transcendence basis
whose distinguished element is x. For every beta algebraic over the
other generators, the determinant of the corresponding log chart has the
needed simple reciprocal form. -/
theorem exists_moving_dlog_basis {F K I : Type*} [Field F] [Field K] [CharZero K]
    [Algebra F K] [Fintype I] [DecidableEq I]
    (a : I → K) (ha : IsTranscendenceBasis F a) (j : I)
    (hne : ∀ i ≠ j, a i ≠ 0) :
    ∃ b : Basis I K Ω[K⁄F], b j = D F K (a j) ∧
      (∀ i ≠ j, b i = dlog F (a i)) ∧
      ∀ beta ∈ (IntermediateField.adjoin F (Set.range (fun i : {i : I // i ≠ j} => a i))).acl,
      b.det (Function.update b j (dlog F (a j - beta))) = (a j - beta)⁻¹ := by
  classical
  let w (i : I) : Kˣ := if h : i = j then 1 else (Units.mk0 (a i) (hne i h))⁻¹
  let b := (kaehlerBasis ha).unitsSMul w
  have hb : b j = D F K (a j) := by
    simp [b, w, Basis.unitsSMul_apply]
  have hbi (i : I) (hi : i ≠ j) : b i = dlog F (a i) := by
    rw [show b = (kaehlerBasis ha).unitsSMul w from rfl, Basis.unitsSMul_apply,
      kaehlerBasis_apply, dlog]
    simp [w, hi, Units.smul_def]
  refine ⟨b, hb, hbi, ?_⟩
  intro beta hbeta
  apply moving_dlog_det b j (a j) beta hb
  have hspan := (mem_dSpan (F := F) (E := K)).mpr hbeta
  have hker : dSpan F (Set.range (fun i : {i : I // i ≠ j} => a i)) ≤
      LinearMap.ker (b.coord j) := by
    refine dSpan_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    rw [LinearMap.mem_ker, ← self_smul_dlog F (a i), ← hbi i i.property,
      map_smul, Basis.coord_apply, b.repr_self_apply, if_neg i.property, smul_zero]
  exact hker hspan

#print axioms basis_det_update
#print axioms moving_dlog_det
#print axioms exists_moving_dlog_basis

end OAI.NumberTheory.Vojta.Geometry
