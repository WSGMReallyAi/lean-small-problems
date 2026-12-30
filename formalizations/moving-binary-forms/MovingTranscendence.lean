module

public import MovingSmallHeight
public import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! A large-height point cannot be algebraic over the sublinear-height
coefficient field. This proves root closure of that field, including
transfer from ultraproduct polynomial relations to pointwise nonzero
specialized polynomials. -/

@[expose] public section
namespace OAI.NumberTheory.Vojta.Geometry.Ultrafield

open Filter Polynomial OAI.NumberTheory.Transcendence.Arith

variable {ι : Type} {u : Ultrafilter ι} {F : ι → Type}
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]

theorem smallHeight_of_root {H : ι → ℝ} (hH : Tendsto H u atTop)
    (p : Polynomial (Ultrafield u F)) (hp : p ≠ 0)
    (hs : ∀ j ∈ p.support, smallHeight H (p.coeff j))
    {x : Ultrafield u F} (hx : p.IsRoot x) : smallHeight H x := by
  classical
  let P : Polynomial (∀ i, F i) :=
    ∑ j ∈ p.support, monomial j (rep (p.coeff j))
  have hP j : P.coeff j = if j ∈ p.support then rep (p.coeff j) else 0 := by
    change (∑ a ∈ p.support, monomial a (rep (p.coeff a))).coeff j = _
    rw [← lcoeff_apply, map_sum]
    simp only [lcoeff_apply, coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hmap : P.map (mk (u := u)) = p := by
    ext j
    rw [coeff_map, hP]
    by_cases hj : j ∈ p.support
    · simp only [if_pos hj, mk_rep]
    · simp only [if_neg hj, map_zero]
      exact (notMem_support_iff.mp hj).symm
  let Q (i : ι) : Polynomial (F i) := P.map (Pi.evalRingHom F i)
  have hQ (i : ι) (j : ℕ) (hj : j ∈ p.support) :
      (Q i).coeff j = rep (p.coeff j) i := by
    simp only [Q, coeff_map, hP, if_pos hj, Pi.evalRingHom_apply]
  have hQsub (i : ι) : (Q i).support ⊆ p.support := by
    intro j hj
    by_contra h
    have hz : (Q i).coeff j = 0 := by
      simp only [Q, coeff_map, hP, if_neg h, map_zero]
    exact (mem_support_iff.mp hj) hz
  have hj0 : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hjmem : p.natDegree ∈ p.support := mem_support_iff.mpr hj0
  have hnz : ∀ᶠ i in u, Q i ≠ 0 := by
    have he : ∀ᶠ i in u, rep (p.coeff p.natDegree) i ≠ 0 :=
      mk_ne_zero.mp (by simpa only [mk_rep] using hj0)
    filter_upwards [he] with i hi
    intro hz
    exact hi ((hQ i _ hjmem).symm.trans (by rw [hz, coeff_zero]))
  have hroot : ∀ᶠ i in u, (Q i).IsRoot (rep x i) := by
    have hzero : mk (u := u) (P.eval (rep x)) = 0 := by
      rw [← eval_map_apply, hmap, mk_rep]
      exact hx
    filter_upwards [mk_eq_zero.mp hzero] with i hi
    change (P.map (Pi.evalRingHom F i)).eval (Pi.evalRingHom F i (rep x)) = 0
    rw [eval_map_apply]
    exact hi
  intro eps he
  let delta : ℝ := eps / (2 * ((p.support.card : ℝ) + 1))
  have hd : 0 < delta := by unfold delta; positivity
  have hA : ∀ᶠ i in u, ∀ j : p.support, height (rep (p.coeff j) i) ≤ delta * H i :=
    eventually_all.mpr fun j => hs j j.property delta hd
  filter_upwards [hA, hnz, hroot,
    hH.eventually (eventually_ge_atTop (Real.log 2 / (eps/2))),
    hH.eventually (eventually_ge_atTop (0 : ℝ))] with i hi hni hri hLi hHi
  have hlog : Real.log 2 ≤ eps/2 * H i := by
    have hh := (div_le_iff₀ (show 0 < eps/2 by positivity)).mp hLi
    simpa only [mul_comm] using hh
  have hsum : ∑ j ∈ (Q i).support, height ((Q i).coeff j) ≤
      ∑ j ∈ p.support, height ((Q i).coeff j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (hQsub i) (fun j _ _ => height_nonneg _)
  have hsum' : ∑ j ∈ p.support, height ((Q i).coeff j) ≤
      (p.support.card : ℝ) * (delta * H i) := by
    calc
      _ ≤ ∑ j ∈ p.support, delta * H i := Finset.sum_le_sum fun j hj => by
        rw [hQ i j hj]
        exact hi ⟨j,hj⟩
      _ = _ := by simp
  have hratio : (p.support.card : ℝ) * delta ≤ eps/2 := by
    unfold delta
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 2 * ((p.support.card : ℝ) + 1) by positivity)).mpr
    nlinarith
  have hmul : (p.support.card : ℝ) * (delta * H i) ≤ eps/2 * H i := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hratio hHi
  have hrootbound := height_root_le_sum_support (Q i) hni hri
  linarith

#print axioms smallHeight_of_root

/-- An algebraic element over a sublinear-height intermediate field has
sublinear height itself. This uses the actual polynomial root relation. -/
theorem smallHeight_of_isAlgebraic {H : ι → ℝ} (hH : Tendsto H u atTop)
    (L : IntermediateField ℚ (Ultrafield u F))
    (hs : ∀ y : L, smallHeight H (y : Ultrafield u F))
    {x : Ultrafield u F} (hx : IsAlgebraic L x) : smallHeight H x := by
  obtain ⟨p,hp,hr⟩ := hx
  let q := p.map (algebraMap L (Ultrafield u F))
  refine smallHeight_of_root hH q (Polynomial.map_ne_zero hp) ?_ ?_
  · intro j _
    change smallHeight H ((p.map (algebraMap L (Ultrafield u F))).coeff j)
    rw [coeff_map]
    exact hs (p.coeff j)
  · change (p.map (algebraMap L (Ultrafield u F))).eval x = 0
    simpa only [aeval_def, eval₂_eq_eval_map] using hr

/-- An element retaining a positive proportion of the scale is
transcendental over any intermediate field consisting of small elements. -/
theorem transcendental_of_positive_height {H : ι → ℝ} (hH : Tendsto H u atTop)
    (L : IntermediateField ℚ (Ultrafield u F))
    (hs : ∀ y : L, smallHeight H (y : Ultrafield u F))
    {x : Ultrafield u F} {alpha : ℝ} (ha : 0 < alpha)
    (hx : ∀ᶠ i in u, alpha * H i ≤ height (rep x i)) :
    Transcendental L x := by
  intro hAlg
  have hh := smallHeight_of_isAlgebraic hH L hs hAlg (alpha/2) (by positivity)
  have hfalse : ∀ᶠ _i : ι in (u : Filter ι), False := by
    filter_upwards [hx, hh, hH.eventually (eventually_ge_atTop (1 : ℝ))] with i hi hj hk
    have hpos : 0 < alpha * H i := mul_pos ha (by linarith)
    linarith
  exact hfalse.exists.choose_spec

#print axioms smallHeight_of_isAlgebraic
#print axioms transcendental_of_positive_height


end OAI.NumberTheory.Vojta.Geometry.Ultrafield
