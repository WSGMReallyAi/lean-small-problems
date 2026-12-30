module

public import MovingPlaceLocal
public import MovingPlaceSum
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

/-! Global penalty bound for J when all log coordinates except one are
nonzero algebraic integers, and the one remaining coordinate can only
be nonunit above a specified finite set of rational primes. -/

@[expose] public section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Filter Function Finset OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]

noncomputable def primeCost (P : Finset Nat.Primes) (q : Option Nat.Primes) : ℝ :=
  q.elim 0 fun p => if p ∈ P then Real.log (p.val : ℝ) else 0

theorem primeCost_nonneg (P : Finset Nat.Primes) (q : Option Nat.Primes) :
    0 ≤ primeCost P q := by
  classical
  cases q with
  | none => simp [primeCost]
  | some p =>
    change 0 ≤ (if p ∈ P then Real.log (p.val : ℝ) else 0)
    split_ifs
    · exact Real.log_nonneg (by exact_mod_cast p.property.one_le)
    · norm_num

theorem penalty_nonneg {I : Type} (v : Place K) (f : I → K) :
    0 ≤ penalty v f := by
  classical
  unfold penalty
  split_ifs
  · norm_num
  · cases v with
    | inf w => simp [step]
    | fin w =>
      unfold step
      positivity

noncomputable def movingHeightAt (v : Place K) (x : K) :=
  Real.log (max 1 (v.abv x))

private lemma movingHeightAt_nonneg (v : Place K) (x : K) : 0 ≤ movingHeightAt v x :=
  Real.log_nonneg (le_max_left _ _)

theorem moving_penalty_local {I : Type} [Fintype I]
    (P : Finset Nat.Primes) (b : I → K) (hint : ∀ j, IsIntegral ℤ (b j))
    (hb : ∀ j, b j ≠ 0) (t : K) (v : Place K)
    (ht : ∀ w : FinPlace K, v = Place.fin w → w.abv t ≠ 1 → w.resPrime ∈ P) :
    penalty v (Sum.elim b (fun _ : Unit => t)) ≤
      primeCost P v.base + ∑ j, movingHeightAt v ((b j)⁻¹) := by
  classical
  have hpos : 0 ≤ primeCost P v.base := primeCost_nonneg _ _
  have hsum : 0 ≤ ∑ j, movingHeightAt v ((b j)⁻¹) :=
    Finset.sum_nonneg fun j _ => movingHeightAt_nonneg _ _
  by_cases hall : ∀ i, v.abv ((Sum.elim b (fun _ : Unit => t)) i) = 1
  · rw [penalty, if_pos hall]
    linarith
  · rw [penalty, if_neg hall]
    cases v with
    | inf w =>
      simp only [step]
      linarith
    | fin w =>
      by_cases h : w.abv t = 1
      · obtain ⟨i, hi⟩ := not_forall.mp hall
        cases i with
        | inr u => exact False.elim (hi h)
        | inl j =>
          have hj : w.abv (b j) ≠ 1 := hi
          have hle : w.abv (b j) ≤ 1 := abv_le_one_of_isIntegral w.isNonarchimedean (hint j)
          have hlt := lt_of_le_of_ne hle hj
          have hstep := w.penalty_step_le_neg_log (hb j) hlt
          have hlog : -Real.log (w.abv (b j)) ≤ movingHeightAt (Place.fin w) (b j)⁻¹ := by
            unfold movingHeightAt
            rw [Place.abv_fin, map_inv₀, ← Real.log_inv]
            exact Real.log_le_log (inv_pos.mpr (w.abv.pos (hb j))) (le_max_right _ _)
          have hsumj : movingHeightAt (Place.fin w) (b j)⁻¹ ≤ ∑ l, movingHeightAt (Place.fin w) (b l)⁻¹ :=
            Finset.single_le_sum (f := fun l => movingHeightAt (Place.fin w) ((b l)⁻¹))
              (fun l _ => movingHeightAt_nonneg _ _) (Finset.mem_univ j)
          linarith
      · have hp := ht w rfl h
        have hstep := w.penalty_step_le_log_prime
        have hcost : primeCost P (Place.fin w).base = Real.log (w.resPrime.val : ℝ) := by
          simp [primeCost, hp]
        rw [hcost]
        linarith

theorem moving_primeCost_sum (P : Finset Nat.Primes) :
    (∑ᶠ v : Place K, v.weight * primeCost P v.base) =
      ∑ p ∈ P, Real.log (p.val : ℝ) := by
  classical
  let S := P.image some
  have hh : Function.support (primeCost P) ⊆ ↑S := by
    intro q hq
    cases q with
    | none => exact False.elim (hq (by simp [primeCost]))
    | some p =>
      by_contra h
      have hn : p ∉ P := by
        intro hp
        exact h (Finset.mem_image.mpr ⟨p,hp,rfl⟩)
      exact hq (by simp [primeCost, hn])
  have hf : HasFiniteSupport (primeCost P) := S.finite_toSet.subset hh
  rw [Place.weighted_base K hf, finsum_eq_sum_of_support_subset _ hh]
  unfold S
  rw [Finset.sum_image]
  · exact Finset.sum_congr rfl fun p hp => by simp [primeCost, hp]
  · intro p _ q _ h
    exact Option.some.inj h

theorem moving_penalty_global {I : Type} [Fintype I]
    (P : Finset Nat.Primes) (b : I → K) (hint : ∀ j, IsIntegral ℤ (b j))
    (hb : ∀ j, b j ≠ 0) (t : Place K → K)
    (ht : ∀ w : FinPlace K, w.abv (t (Place.fin w)) ≠ 1 → w.resPrime ∈ P) :
    (∑ᶠ v : Place K, v.weight * penalty v (Sum.elim b (fun _ : Unit => t v))) ≤
      (∑ p ∈ P, Real.log (p.val : ℝ)) + ∑ j, height (b j) := by
  classical
  let A (v : Place K) := v.weight * penalty v (Sum.elim b (fun _ : Unit => t v))
  let C (v : Place K) := v.weight * primeCost P v.base
  let B (v : Place K) := v.weight * ∑ j, movingHeightAt v ((b j)⁻¹)
  have hle (v : Place K) : A v ≤ C v + B v := by
    unfold A C B
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left (moving_penalty_local P b hint hb (t v) v ?_) v.weight_pos.le
    intro w he hn
    subst v
    exact ht w hn
  have hA0 (v : Place K) : 0 ≤ A v :=
    mul_nonneg v.weight_pos.le (penalty_nonneg _ _)
  have hC : HasFiniteSupport C := by
    have hf : HasFiniteSupport (primeCost P) :=
      (P.image some).finite_toSet.subset (by
        intro q hq
        cases q with
        | none => exact False.elim (hq (by simp [primeCost]))
        | some p =>
          by_contra h
          have hn : p ∉ P := fun hp => h (Finset.mem_image.mpr ⟨p,hp,rfl⟩)
          exact hq (by simp [primeCost, hn]))
    exact (Place.hasFiniteSupport_base (K := K) hf).subset fun v hv => by
      by_contra h
      have hz : primeCost P v.base = 0 := by simpa [Function.support] using h
      exact hv (by change v.weight * primeCost P v.base = 0; rw [hz, mul_zero])
  have hlocal (j : I) : ∀ᶠ v : Place K in cofinite, movingHeightAt v ((b j)⁻¹) = 0 :=
    (Place.eventually_le_one ((b j)⁻¹)).mono fun v hv => by
      change Real.log (max 1 (v.abv ((b j)⁻¹))) = 0
      rw [max_eq_left hv, Real.log_one]
  have hB : HasFiniteSupport B := by
    apply eventually_cofinite.mp
    filter_upwards [eventually_all.mpr hlocal] with v hv
    simp [B, hv]
  have hCB : HasFiniteSupport (C+B) := hC.add hB
  have hA : HasFiniteSupport A := hCB.subset fun v hv => by
    by_contra h
    have hz : C v + B v = 0 := by simpa [Function.support, Pi.add_apply] using h
    have hh : A v ≤ 0 := (hle v).trans_eq hz
    exact hv (le_antisymm hh (hA0 v))
  have hs := finsum_le_finsum hA hCB hle
  change (∑ᶠ v : Place K, A v) ≤ (∑ᶠ v : Place K, (C v + B v)) at hs
  rw [finsum_add_distrib hC hB] at hs
  have hcs : ∑ᶠ v : Place K, C v = ∑ p ∈ P, Real.log (p.val : ℝ) := moving_primeCost_sum P
  have hbs : ∑ᶠ v : Place K, B v = ∑ j, height (b j) := by
    unfold B
    simp_rw [Finset.mul_sum]
    rw [← sum_finsum_comm]
    · refine Finset.sum_congr rfl fun j _ => ?_
      change (∑ᶠ v : Place K, v.weight * Real.log (max 1 (v.abv ((b j)⁻¹)))) = _
      rw [← height_eq_weighted_log_max, height_inv]
    · intro j _
      apply eventually_cofinite.mp
      filter_upwards [hlocal j] with v hv
      rw [hv, mul_zero]
  rw [hcs,hbs] at hs
  exact hs

#print axioms moving_penalty_local
#print axioms moving_primeCost_sum
#print axioms moving_penalty_global

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
