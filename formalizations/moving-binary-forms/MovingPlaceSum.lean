module

public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
public import OAI.NumberTheory.Transcendence.Arith.Place.Budget

/-! The exact global product-formula identity and normalized height
formula required in the J -> M proof. These sum over actual Places in
an arbitrary number field, rather than an abstract finite model. -/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Arith

open Finset Function

variable {K : Type*} [Field K] [NumberField K]

theorem height_eq_weighted_log_max (x : K) :
    height x = ∑ᶠ v : Place K, v.weight * Real.log (max 1 (v.abv x)) := by
  rw [height_eq, Height.logHeight₁_eq_logHeight,
    Place.logHeight_eq_finsum (Set.finite_range _), div_eq_mul_inv, finsum_mul]
  congr 1
  funext v
  have hm : v.abvMax ![x,1] = max 1 (v.abv x) := by
    apply le_antisymm
    · refine v.abvMax_le (by positivity) ?_
      intro i
      fin_cases i
      · simpa using le_max_right (1 : ℝ) (v.abv x)
      · simpa using le_max_left (1 : ℝ) (v.abv x)
    · apply max_le
      · simpa using v.le_abvMax (Set.finite_range (![x,1] : Fin 2 → K)) (1 : Fin 2)
      · simpa using v.le_abvMax (Set.finite_range (![x,1] : Fin 2 → K)) (0 : Fin 2)
  rw [hm, Place.weight]
  ring

theorem moving_selected_product_formula {I : Type*} [Fintype I] [DecidableEq I]
    (t : I → K) (sel : Place K → I) :
    (∑ᶠ v : Place K, v.weight * Real.log (v.abv ((t (sel v))⁻¹))) =
      ∑ᶠ v : Place K, v.weight *
        (∑ j ∈ Finset.univ.erase (sel v), Real.log (v.abv (t j))) := by
  classical
  let L (v : Place K) (j : I) := Real.log (v.abv (t j))
  have hfin (j : I) : (Function.support (fun v : Place K => L v j)).Finite :=
    Place.hasFiniteSupport_log (t j)
  let S : Finset (Place K) := Finset.univ.biUnion fun j => (hfin j).toFinset
  have hS (v : Place K) (hv : v ∉ S) (j : I) : L v j = 0 := by
    by_contra h
    apply hv
    unfold S
    apply Finset.mem_biUnion.mpr
    exact ⟨j, Finset.mem_univ j, (Set.Finite.mem_toFinset _).mpr h⟩
  have hsupport (j : I) : Function.support (fun v : Place K => v.weight * L v j) ⊆ ↑S := by
    intro v hv
    by_contra h
    exact hv (by change v.weight * L v j = 0; rw [hS v h j, mul_zero])
  have hp (j : I) : ∑ v ∈ S, v.weight * L v j = 0 := by
    rw [← finsum_eq_sum_of_support_subset _ (hsupport j)]
    exact Place.product_formula (t j)
  have hsum : ∑ v ∈ S, v.weight * (∑ j, L v j) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [hp, Finset.sum_const_zero]
  have hErase (v : Place K) :
      (∑ j ∈ Finset.univ.erase (sel v), L v j) =
        (∑ j, L v j) - L v (sel v) := by
    have h := Finset.sum_erase_add Finset.univ (fun j => L v j) (Finset.mem_univ (sel v))
    linarith
  have hleft : Function.support (fun v : Place K =>
      v.weight * Real.log (v.abv ((t (sel v))⁻¹))) ⊆ ↑S := by
    intro v hv
    by_contra h
    exact hv (by change v.weight * Real.log (v.abv ((t (sel v))⁻¹)) = 0; rw [map_inv₀, Real.log_inv, show Real.log (v.abv (t (sel v))) = 0 from hS v h _, neg_zero, mul_zero])
  have hright : Function.support (fun v : Place K =>
      v.weight * (∑ j ∈ Finset.univ.erase (sel v), L v j)) ⊆ ↑S := by
    intro v hv
    by_contra h
    exact hv (by simp [hS v h])
  change _ = ∑ᶠ v : Place K, v.weight * (∑ j ∈ Finset.univ.erase (sel v), L v j)
  rw [finsum_eq_sum_of_support_subset _ hleft, finsum_eq_sum_of_support_subset _ hright]
  simp_rw [map_inv₀, Real.log_inv, show ∀ v : Place K, Real.log (v.abv (t (sel v))) = L v (sel v) from fun _ => rfl,
    hErase, mul_sub, mul_neg, Finset.sum_sub_distrib, hsum, Finset.sum_neg_distrib, zero_sub]

#print axioms height_eq_weighted_log_max
#print axioms moving_selected_product_formula

end OAI.NumberTheory.Transcendence.Arith
