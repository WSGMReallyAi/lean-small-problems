module

public import MovingGlobalHeight
public import MovingPenalty

/-! Combine the already checked global root-height lower bound and
global penalty upper bound against one actual Jacobian estimate.
This is the single-number-field arithmetic deduction at the end
of J -> M; the ultraproduct supplies the premise hJ eventually. -/

@[expose] public section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Filter Function Finset OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]

theorem exists_nearest_root {I : Type} [Fintype I] [Nonempty I]
    (beta : I → K) (x : K) :
    ∃ sel : Place K → I, ∀ (v : Place K) j,
      v.abv (x-beta (sel v)) ≤ v.abv (x-beta j) := by
  classical
  have hex (v : Place K) : ∃ j : I, ∀ l : I,
      v.abv (x-beta j) ≤ v.abv (x-beta l) := by
    obtain ⟨j,_,hj⟩ := Finset.exists_min_image (s := Finset.univ)
      (fun j : I => v.abv (x-beta j)) Finset.univ_nonempty
    exact ⟨j,fun l => hj l (Finset.mem_univ l)⟩
  choose sel hs using hex
  exact ⟨sel,hs⟩

theorem moving_arithmetic_deduction {I B : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype B] (beta : I → K) (x : K) (hdist : Function.Injective beta) (hx : ∀ j, x ≠ beta j)
    (b : B → K) (hint : ∀ j, IsIntegral ℤ (b j)) (hb : ∀ j, b j ≠ 0)
    (P : Finset Nat.Primes) (sel : Place K → I)
    (hsel : ∀ (v : Place K) j, v.abv (x-beta (sel v)) ≤ v.abv (x-beta j))
    (hmark : ∀ w : FinPlace K, w.abv (x-beta (sel (Place.fin w))) ≠ 1 → w.resPrime ∈ P)
    (bound : ℝ)
    (hJ : (∑ᶠ v : Place K, v.weight *
      (Real.log (v.abv ((x-beta (sel v))⁻¹)) -
         penalty v (Sum.elim b (fun _ : Unit => x-beta (sel v))))) ≤ bound) :
    ((Fintype.card I - 1 : ℕ) : ℝ) * height x ≤
      bound + (∑ p ∈ P, Real.log (p.val : ℝ)) + (∑ j, height (b j)) +
      2 * ((Fintype.card I - 1 : ℕ) : ℝ) * Real.log 2 +
      (∑ j, height (beta j)) + ∑ j, ∑ l, height (beta l-beta j) := by
  classical
  let L (v : Place K) := v.weight * Real.log (v.abv ((x-beta (sel v))⁻¹))
  let C (v : Place K) := v.weight * penalty v (Sum.elim b (fun _ : Unit => x-beta (sel v)))
  have hL : HasFiniteSupport L := by
    apply eventually_cofinite.mp
    have h0 : ∀ᶠ v : Place K in cofinite, ∀ j, Real.log (v.abv ((x-beta j)⁻¹)) = 0 :=
      eventually_all.mpr fun j => Place.eventually_log ((x-beta j)⁻¹)
    filter_upwards [h0] with v hv
    change v.weight * Real.log (v.abv ((x-beta (sel v))⁻¹)) = 0
    rw [hv (sel v),mul_zero]
  have hC : HasFiniteSupport C := by
    apply eventually_cofinite.mp
    have hb1 : ∀ᶠ v : Place K in cofinite, ∀ j, v.abv (b j) = 1 :=
      eventually_all.mpr fun j => Place.eventually_one (hb j)
    have ht1 : ∀ᶠ v : Place K in cofinite, ∀ j, v.abv (x-beta j) = 1 :=
      eventually_all.mpr fun j => Place.eventually_one (sub_ne_zero.mpr (hx j))
    filter_upwards [hb1,ht1] with v hbi hti
    have hu : ∀ i : B ⊕ Unit, v.abv (Sum.elim b (fun _ : Unit => x-beta (sel v)) i) = 1 := by
      intro i
      cases i with
      | inl j => exact hbi j
      | inr j => exact hti (sel v)
    change v.weight * penalty v (Sum.elim b (fun _ : Unit => x-beta (sel v))) = 0
    rw [penalty, if_pos hu, mul_zero]
  have hJ' : (∑ᶠ v : Place K, L v) - (∑ᶠ v : Place K, C v) ≤ bound := by
    rw [← finsum_sub_distrib hL hC]
    simpa only [L,C,← mul_sub] using hJ
  have hlow := moving_global_height_lower beta x hdist hx sel hsel
  have hcost := moving_penalty_global P b hint hb (fun v => x-beta (sel v)) hmark
  change ((Fintype.card I - 1 : ℕ) : ℝ) * height x ≤
    (∑ᶠ v : Place K, L v) +
      2 * ((Fintype.card I - 1 : ℕ) : ℝ) * Real.log 2 +
      (∑ j, height (beta j)) + ∑ j, ∑ l, height (beta l-beta j) at hlow
  change (∑ᶠ v : Place K, C v) ≤ (∑ p ∈ P, Real.log (p.val : ℝ)) +
    ∑ j, height (b j) at hcost
  linarith

#print axioms exists_nearest_root
#print axioms moving_arithmetic_deduction

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
