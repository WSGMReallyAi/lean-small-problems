module
public import MovingSmallBasis
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots
public import Mathlib.RingTheory.Polynomial.IntegralNormalization
public import Mathlib.FieldTheory.SplittingField.Construction

/-! Uniform moving-polynomial inequality for arbitrary fixed degree.
The field is the actual splitting field of the rational polynomial,
and integral normalized roots are constructed, not postulated. -/

@[expose] public section
namespace OAI.NumberTheory.Vojta.Geometry
open Module Polynomial Finset OAI.NumberTheory.Transcendence.Arith

structure MovingPolynomialPoint (d : ℕ) where
  p : ℤ[X]
  q : ℚ
  B : ℕ
  hdeg : p.natDegree = d
  hsep : (p.map (Int.castRingHom ℚ)).Separable
  hnonzero : p.eval₂ (Int.castRingHom ℚ) q ≠ 0
  hB : 1 ≤ B
  hcoeff : ∀ i, (p.coeff i).natAbs ≤ B

namespace MovingPolynomialPoint
variable {d : ℕ}

noncomputable def f (s : MovingPolynomialPoint d) : ℚ[X] := s.p.map (Int.castRingHom ℚ)

noncomputable def K (s : MovingPolynomialPoint d) : Type := s.f.SplittingField
noncomputable instance (s : MovingPolynomialPoint d) : Field s.K := inferInstanceAs (Field s.f.SplittingField)
noncomputable instance (s : MovingPolynomialPoint d) : NumberField s.K :=
  NumberField.of_module_finite ℚ s.f.SplittingField

theorem f_ne_zero (s : MovingPolynomialPoint d) : s.f ≠ 0 := s.hsep.ne_zero
theorem p_ne_zero (s : MovingPolynomialPoint d) : s.p ≠ 0 := fun h => s.f_ne_zero (by simp [f,h])

def scale (s : MovingPolynomialPoint d) : ℤ := s.p.leadingCoeff

theorem scale_ne (s : MovingPolynomialPoint d) : s.scale ≠ 0 :=
  leadingCoeff_ne_zero.mpr s.p_ne_zero

theorem f_degree (s : MovingPolynomialPoint d) : s.f.natDegree = d := by
  unfold f; rw [natDegree_map_of_leadingCoeff_ne_zero _ (Int.cast_ne_zero.mpr s.scale_ne), s.hdeg]

noncomputable def rootEquiv (s : MovingPolynomialPoint d) : Fin d ≃ s.f.rootSet s.K :=
  by
  classical
  apply Fintype.equivOfCardEq
  rw [Fintype.card_fin]
  exact ((card_rootSet_eq_natDegree (K := s.K) (show s.f.Separable from s.hsep) (SplittingField.splits s.f)).trans s.f_degree).symm

noncomputable def theta (s : MovingPolynomialPoint d) (i : Fin d) : s.K := s.rootEquiv i

noncomputable def beta (s : MovingPolynomialPoint d) (i : Fin d) : s.K :=
  (s.scale : s.K) * s.theta i

theorem theta_mem (s : MovingPolynomialPoint d) (i : Fin d) : s.theta i ∈ s.f.rootSet s.K :=
  (s.rootEquiv i).property

theorem theta_root (s : MovingPolynomialPoint d) (i : Fin d) : s.f.aeval (s.theta i) = 0 :=
  aeval_eq_zero_of_mem_rootSet (s.theta_mem i)

theorem theta_range (s : MovingPolynomialPoint d) : Set.range s.theta = s.f.rootSet s.K := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩; exact s.theta_mem i
  · intro hx
    obtain ⟨i,hi⟩ := s.rootEquiv.surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val hi⟩

theorem beta_injective (s : MovingPolynomialPoint d) : Function.Injective s.beta := by
  intro i j h
  apply s.rootEquiv.injective
  apply Subtype.ext
  apply mul_left_cancel₀ (Int.cast_ne_zero.mpr s.scale_ne)
  exact h

theorem theta_root_int (s : MovingPolynomialPoint d) (i : Fin d) : s.p.aeval (s.theta i) = 0 := by
  have ht := s.theta_root i
  rw [f,aeval_def,eval₂_map] at ht
  have hm : (algebraMap ℚ s.K).comp (Int.castRingHom ℚ) = algebraMap ℤ s.K := Subsingleton.elim _ _
  rwa [hm] at ht

theorem beta_integral (s : MovingPolynomialPoint d) (i : Fin d) : IsIntegral ℤ (s.beta i) := by
  refine ⟨s.p.integralNormalization, monic_integralNormalization s.p_ne_zero, ?_⟩
  have ht := s.theta_root_int i
  have hnorm := integralNormalization_aeval_eq_zero ht (fun z h => Int.cast_eq_zero.mp h)
  simpa [beta,scale,aeval_def] using hnorm

theorem beta_generate (s : MovingPolynomialPoint d) :
    IntermediateField.adjoin ℚ (Set.range s.beta) = ⊤ := by
  have ht : IntermediateField.adjoin ℚ (Set.range s.theta) = ⊤ := by
    rw [← IntermediateField.toSubalgebra_inj, s.theta_range,
      IntermediateField.adjoin_toSubalgebra, IntermediateField.top_toSubalgebra]
    exact SplittingField.adjoin_rootSet s.f
  rw [← top_le_iff, ← ht, IntermediateField.adjoin_le_iff]
  rintro _ ⟨i,rfl⟩
  have hm : s.beta i ∈ IntermediateField.adjoin ℚ (Set.range s.beta) :=
    IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
  have hi := (IntermediateField.adjoin ℚ (Set.range s.beta)).div_mem hm
    ((IntermediateField.adjoin ℚ (Set.range s.beta)).intCast_mem s.scale)
  rw [beta, mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr s.scale_ne)] at hi
  exact hi

theorem degree_bound (s : MovingPolynomialPoint d) : Module.finrank ℚ s.K ≤ d^d := by
  have hD : jointDegree s.theta = Module.finrank ℚ s.K := by
    unfold jointDegree
    have ht : IntermediateField.adjoin ℚ (Set.range s.theta) = ⊤ := by
      rw [← IntermediateField.toSubalgebra_inj, s.theta_range,
        IntermediateField.adjoin_toSubalgebra, IntermediateField.top_toSubalgebra]
      exact SplittingField.adjoin_rootSet s.f
    rw [ht,IntermediateField.finrank_top']
  rw [← hD]
  refine (jointDegree_le_prod s.theta).trans ?_
  calc
    _ ≤ ∏ _i : Fin d, d := Finset.prod_le_prod (fun i _ => by
      exact (natDegree_le_of_dvd (minpoly.dvd ℚ _ (s.theta_root i)) s.f_ne_zero).trans (le_of_eq s.f_degree))
    _ = _ := by simp

noncomputable def cost (s : MovingPolynomialPoint d) : ℝ := 1 + Real.log s.B

theorem cost_ge (s : MovingPolynomialPoint d) : 1 ≤ s.cost := by
  unfold cost
  linarith [Real.log_nonneg (show 1 ≤ (s.B : ℝ) by exact_mod_cast s.hB)]

theorem scale_height (s : MovingPolynomialPoint d) : height (s.scale : ℚ) ≤ s.cost := by
  rw [height_intCast]
  have hb : (1 : ℝ) ≤ s.B := by exact_mod_cast s.hB
  have hn : ‖s.scale‖ ≤ (s.B : ℝ) := by
    rw [Int.norm_eq_abs,← Int.cast_abs,← Nat.cast_natAbs]
    exact_mod_cast s.hcoeff s.p.natDegree
  have h := Real.log_le_log (by positivity : 0 < max 1 ‖s.scale‖) (max_le hb hn)
  unfold cost
  linarith

theorem theta_height (s : MovingPolynomialPoint d) (i : Fin d) :
    height (s.theta i) ≤ s.cost := by
  let P := s.p.map (Int.castRingHom s.K)
  have hp : P ≠ 0 := (Polynomial.map_ne_zero_iff (Int.cast_injective (α := s.K))).mpr s.p_ne_zero
  have hr : P.IsRoot (s.theta i) := by
    have hh := s.theta_root_int i
    simpa [P,Polynomial.IsRoot,eval_map,aeval_def] using hh
  have hh := height_root_le hp hr
  have hcoeff : projectiveHeight P.coeff ≤ Real.log s.B := by
    refine (projectiveHeight_le_affineHeight _).trans ?_
    have heq : P.coeff = fun j => (s.p.coeff j : s.K) := by ext j; simp [P]
    rw [heq]
    apply affineHeight_intCast_le _ (Real.log_nonneg (by exact_mod_cast s.hB))
    intro j
    rw [Real.exp_log (by exact_mod_cast Nat.zero_lt_of_lt s.hB), Int.norm_eq_abs,
      ← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast s.hcoeff j
  unfold cost
  linarith [hh,hcoeff,Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)]

theorem beta_height (s : MovingPolynomialPoint d) (i : Fin d) :
    height (s.beta i) ≤ 2*s.cost := by
  unfold beta
  have hh := height_mul_le (s.scale : s.K) (s.theta i)
  rw [height_intCast] at hh
  have hs := s.scale_height
  rw [height_intCast] at hs
  linarith [s.theta_height i]

def value (s : MovingPolynomialPoint d) : ℤ :=
  (s.q.den : ℤ) * ∑ i ∈ Finset.range (d+1),
    s.p.coeff i * s.q.num^i * (s.q.den : ℤ)^(d-i)

theorem value_cast (s : MovingPolynomialPoint d) :
    (s.value : ℚ) = (s.q.den : ℚ)^(d+1) * s.p.eval₂ (Int.castRingHom ℚ) s.q := by
  unfold value
  push_cast
  rw [eval₂_eq_sum_range,s.hdeg,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ d := by simpa using mem_range.mp hi
  have hh : (s.q.den : ℚ)^(d+1) = (s.q.den : ℚ)^i * (s.q.den : ℚ)^(d-i) * s.q.den := by
    rw [← pow_add, ← pow_succ]
    congr 1
    omega
  rw [hh, ← Rat.mul_den_eq_num s.q, mul_pow]
  simp only [Int.coe_castRingHom]
  ring

theorem value_ne (s : MovingPolynomialPoint d) : s.value ≠ 0 := by
  intro h
  have hv := s.value_cast
  rw [h,Int.cast_zero] at hv
  exact (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr s.q.den_ne_zero)) s.hnonzero) hv.symm

theorem den_dvd_value (s : MovingPolynomialPoint d) : (s.q.den : ℤ) ∣ s.value :=
  dvd_mul_right _ _

theorem root_eval_product (s : MovingPolynomialPoint d) (x : s.K) :
    s.f.aeval x = (s.scale : s.K) * ∏ i : Fin d, (x - s.theta i) := by
  classical
  have hsplit : (s.f.map (algebraMap ℚ s.K)).Splits := SplittingField.splits s.f
  have h := hsplit.aeval_eq_prod_aroots x
  have hc : algebraMap ℚ s.K s.f.leadingCoeff = (s.scale : s.K) := by
    unfold f scale
    rw [leadingCoeff_map_of_injective (Int.cast_injective (α := ℚ)), Int.coe_castRingHom, map_intCast]
  rw [h,hc]
  congr 1
  have hp : ∏ i : Fin d, (x - s.theta i) =
      ∏ r : s.f.rootSet s.K, (x - (r : s.K)) :=
    Fintype.prod_equiv s.rootEquiv _ _ fun _ => rfl
  rw [hp]
  change _ = ∏ r : (s.f.aroots s.K).toFinset, (x - (r : s.K))
  rw [Finset.prod_coe_sort, Finset.prod_eq_multiset_prod, Multiset.toFinset_val]
  have hn : (s.f.aroots s.K).Nodup := Polynomial.nodup_roots (show s.f.Separable from s.hsep).map
  rw [Multiset.dedup_eq_self.mpr hn]

theorem root_product (s : MovingPolynomialPoint d) (hd : 0 < d) :
    ∏ i : Fin d, ((s.scale : s.K)*(s.q : s.K) - s.beta i) =
      (s.scale : s.K)^(d-1) * (s.value : s.K) / (s.q.den : s.K)^(d+1) := by
  have hs : (s.scale : s.K) ≠ 0 := Int.cast_ne_zero.mpr s.scale_ne
  have hn : (s.q.den : s.K) ≠ 0 := Nat.cast_ne_zero.mpr s.q.den_ne_zero
  have hv := congrArg (algebraMap ℚ s.K) s.value_cast
  simp only [map_intCast,map_mul,map_pow,map_natCast] at hv
  have hq : (algebraMap ℚ s.K) s.q = (s.q : s.K) := by
    rw [← Rat.num_div_den s.q]
    simp only [map_div₀,map_intCast,map_natCast,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
  have hf : algebraMap ℚ s.K (s.p.eval₂ (Int.castRingHom ℚ) s.q) = s.f.aeval (s.q : s.K) := by
    rw [f,aeval_def,eval₂_map]
    rw [Polynomial.hom_eval₂, hq]
  rw [hf,s.root_eval_product] at hv
  simp only [beta,← mul_sub,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [hv]
  field_simp
  have hp : (s.scale : s.K)^d = (s.scale : s.K)^(d-1)*(s.scale : s.K) := by
    rw [← pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hd.ne')]
  rw [hp]
  ring

theorem discr_cost (s : MovingPolynomialPoint d) :
    Real.log |(NumberField.discr s.K : ℝ)| / Module.finrank ℚ s.K ≤
      (2 * Real.log ((d^d).factorial : ℝ) + 4*(d^d : ℝ)^3) * s.cost := by
  let D := Module.finrank ℚ s.K
  let L := d^d
  have hD : 1 ≤ D := by exact Module.finrank_pos
  have hDL : D ≤ L := s.degree_bound
  have hh := discr_bound_of_integral_generators s.beta s.beta_generate s.beta_integral
    (2*s.cost) (by linarith [s.cost_ge]) s.beta_height
  have hlog : Real.log (D.factorial : ℝ) ≤ Real.log (L.factorial : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le hDL)
  have hlog0 : 0 ≤ Real.log (L.factorial : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.factorial_pos L)
  have hp : (D : ℝ)^3 ≤ (L : ℝ)^3 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hDL) _
  have hcost0 : 0 ≤ s.cost := by linarith [s.cost_ge]
  have hmain : Real.log |(NumberField.discr s.K : ℝ)| ≤
      (2 * Real.log (L.factorial : ℝ) + 4*(L : ℝ)^3) * s.cost := by
    change Real.log |(NumberField.discr s.K : ℝ)| ≤ _
    change Real.log |(NumberField.discr s.K : ℝ)| ≤
      2 * Real.log (D.factorial : ℝ) + 2*(D : ℝ)^3*(2*s.cost) at hh
    nlinarith [mul_le_mul_of_nonneg_right hp hcost0,
      mul_le_mul_of_nonneg_left s.cost_ge hlog0]
  have hC : 0 ≤ (2*Real.log (L.factorial : ℝ)+4*(L : ℝ)^3)*s.cost := by positivity
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  change Real.log |(NumberField.discr s.K : ℝ)| / (D : ℝ) ≤ _
  apply (div_le_iff₀ (by linarith : 0 < (D : ℝ))).mpr
  have hmul := mul_le_mul_of_nonneg_left hD' hC
  have hmul' : (2*Real.log (L.factorial : ℝ)+4*(L : ℝ)^3)*s.cost ≤
      (2*Real.log (L.factorial : ℝ)+4*(L : ℝ)^3)*s.cost*(D : ℝ) := by simpa only [mul_one] using hmul
  simpa only [L,Nat.cast_pow] using hmain.trans hmul'

end MovingPolynomialPoint
/-- Unconditional moving binary-form estimate in every fixed positive degree.
The constant is uniform over all (separable) integer polynomials of
that degree and all rational inputs with nonzero polynomial value. -/
theorem uniform_moving_polynomial (d : ℕ) (hd : 0 < d) (eta : ℝ) (heta : 0 < eta) :
    ∃ C : ℝ, ∀ s : MovingPolynomialPoint d,
       (((d-1 : ℕ) : ℝ) - eta)*rationalLogHeight s.q ≤ logRad s.value + C*s.cost := by
  classical
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let T : ℝ := 2 + 2*Real.log ((d^d).factorial : ℝ) + 4*(d^d : ℝ)^3
  have htlog : 0 ≤ Real.log ((d^d).factorial : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.factorial_pos (d^d))
  have hT : 2 ≤ T := by unfold T; nlinarith [show 0 ≤ (d^d : ℝ)^3 by positivity]
  have h1 (s : MovingPolynomialPoint d) : height (s.scale : ℚ) ≤ T*s.cost := by
    refine s.scale_height.trans ?_
    have hc : 0 ≤ s.cost := by linarith [s.cost_ge]
    have hh := mul_le_mul_of_nonneg_right (show 1 ≤ T by linarith) hc
    simpa using hh
  have h2 (s : MovingPolynomialPoint d) (j : Fin d) : height (s.beta j) ≤ T*s.cost :=
    (s.beta_height j).trans (mul_le_mul_of_nonneg_right hT (by linarith [s.cost_ge]))
  have h3 (s : MovingPolynomialPoint d) :
      Real.log |(NumberField.discr s.K : ℝ)| / Module.finrank ℚ s.K ≤ T*s.cost := by
    refine s.discr_cost.trans (mul_le_mul_of_nonneg_right ?_ (by linarith [s.cost_ge]))
    unfold T
    linarith
  obtain ⟨C,hC⟩ := uniform_integral_root_data (F := fun s : MovingPolynomialPoint d => s.K)
    (A := Fin d) ⟨d^d, MovingPolynomialPoint.degree_bound⟩
    MovingPolynomialPoint.beta MovingPolynomialPoint.scale MovingPolynomialPoint.value
    MovingPolynomialPoint.q MovingPolynomialPoint.cost MovingPolynomialPoint.cost_ge
    T (by linarith) MovingPolynomialPoint.scale_ne MovingPolynomialPoint.value_ne
    h1 h2 h3 MovingPolynomialPoint.beta_injective MovingPolynomialPoint.beta_integral
    MovingPolynomialPoint.den_dvd_value (fun s => by simpa using s.root_product hd) eta heta
  refine ⟨C, ?_⟩
  intro s
  simpa using hC s

#print axioms uniform_moving_polynomial
#print axioms MovingPolynomialPoint.value_cast
#print axioms MovingPolynomialPoint.root_product
#print axioms MovingPolynomialPoint.discr_cost

#print axioms MovingPolynomialPoint.beta_integral
#print axioms MovingPolynomialPoint.beta_generate
#print axioms MovingPolynomialPoint.theta_height
end OAI.NumberTheory.Vojta.Geometry
