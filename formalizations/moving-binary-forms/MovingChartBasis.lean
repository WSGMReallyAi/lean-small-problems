module

public import MovingJacobianDet
public import OAI.NumberTheory.Transcendence.Fields.Core
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! Choose actual finite chart coordinates from the small roots, then
adjoin the transcendental point x. This produces exactly the log charts
required by the checked Jacobian application, whenever the finite-root
coefficient field and x generate the ambient field. -/

@[expose] public section
namespace OAI.NumberTheory.Vojta.Geometry

open Module IntermediateField KaehlerDifferential OAI.NumberTheory.Transcendence.Fields

theorem exists_moving_chart_basis {F K : Type} [Field F] [Field K] [CharZero K] [Algebra F K]
    (S : Set K) (hfin : S.Finite) (x : K)
    (htrans : Transcendental (adjoin F S) x)
    (hgen : adjoin F (insert x S) = ⊤) :
    ∃ (n : ℕ) (b : Fin n → K) (basis : Basis (Fin n ⊕ Unit) K Ω[K⁄F]),
      (∀ j, b j ∈ S) ∧ (∀ j, b j ≠ 0) ∧
      ∀ beta ∈ S, (x-beta)⁻¹ =
        basis.det (fun k => dlog F (Sum.elim b (fun _ : Unit => x-beta) k)) := by
  classical
  obtain ⟨T,hTS,hTAI,hS⟩ := exists_basis_subset F S
  letI : Fintype ↥T := (hfin.subset hTS).fintype
  let n := Fintype.card ↥T
  let e : Fin n ≃ ↥T := (Fintype.equivFin ↥T).symm
  let b (i : Fin n) : K := e i
  have hbT (i : Fin n) : b i ∈ T := (e i).property
  have hbr : Set.range b = T := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact hbT i
    · intro hy
      refine ⟨e.symm ⟨y,hy⟩, ?_⟩
      change ((e (e.symm ⟨y,hy⟩) : ↥T) : K) = y
      rw [Equiv.apply_symm_apply]
  have hbAI : AlgebraicIndependent F b := hTAI.comp e e.injective
  have hb0 (j : Fin n) : b j ≠ 0 := (hbAI.transcendental j).ne_zero
  let a : Fin n ⊕ Unit → K := Sum.elim b (fun _ => x)
  have hxAI : AlgebraicIndependent (adjoin F S) (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr htrans
  have hsub : adjoin F (Set.range b) ≤ adjoin F S := by
    rw [hbr]
    exact adjoin_le_iff.mpr fun y hy => subset_adjoin F S (hTS hy)
  have haAI : AlgebraicIndependent F a :=
    ai_sum_iff.mpr ⟨hbAI,hxAI.mono_base hsub⟩
  have hTr : T ⊆ Set.range a := by
    intro y hy
    obtain ⟨j,hj⟩ := hbr.symm ▸ hy
    exact ⟨Sum.inl j,hj⟩
  have haTop : (adjoin F (Set.range a)).acl = ⊤ := by
    apply top_unique
    rw [← hgen]
    refine adjoin_le_iff.mpr ?_
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact le_acl _ (subset_adjoin _ _ ⟨Sum.inr (),rfl⟩)
    · exact acl_mono (adjoin_le_iff.mpr fun z hz => subset_adjoin F _ (hTr hz)) (hS hy)
  have ha : IsTranscendenceBasis F a := tb_iff.mpr ⟨haAI,haTop⟩
  let j : Fin n ⊕ Unit := Sum.inr ()
  have hne : ∀ i ≠ j, a i ≠ 0 := by
    intro i hi
    cases i with
    | inl l => exact hb0 l
    | inr l => cases l; exact False.elim (hi rfl)
  obtain ⟨basis,_,hbasis,hdet⟩ := exists_moving_dlog_basis a ha j hne
  refine ⟨n,b,basis,fun l => hTS (hbT l),hb0,?_⟩
  intro beta hbeta
  have hOther : Set.range (fun i : {i : Fin n ⊕ Unit // i ≠ j} => a i) = T := by
    ext y
    constructor
    · rintro ⟨⟨i,hi⟩,rfl⟩
      cases i with
      | inl l => exact hbT l
      | inr l => cases l; exact False.elim (hi rfl)
    · intro hy
      obtain ⟨l,hl⟩ := hbr.symm ▸ hy
      exact ⟨⟨Sum.inl l, by simp [j]⟩,hl⟩
  have hβ : beta ∈ (adjoin F (Set.range (fun i : {i : Fin n ⊕ Unit // i ≠ j} => a i))).acl := by
    rw [hOther]
    exact hS hbeta
  have hD := hdet beta hβ
  have hf : Function.update basis j (dlog F (a j-beta)) =
      fun k => dlog F (Sum.elim b (fun _ : Unit => x-beta) k) := by
    funext k
    cases k with
    | inl l =>
      rw [Function.update_of_ne (show Sum.inl l ≠ j by simp [j])]
      exact hbasis _ (by simp [j])
    | inr l =>
      cases l
      simp [j,a]
  exact hD.symm.trans (congrArg basis.det hf)

#print axioms exists_moving_chart_basis

end OAI.NumberTheory.Vojta.Geometry
