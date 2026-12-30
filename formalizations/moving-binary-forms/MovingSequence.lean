module

public import MovingUltrafield
public import MovingTranscendence
public import MovingChartBasis
public import MovingJacobianApply
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! Construct the actual finite-generated ultraproduct field and chart
from an arbitrary sequence of varying number fields with bounded degree,
small roots and a large-height point. The checked J application then
gives the eventual arithmetic inequality. This still leaves the
construction of such sequences from polynomial counterexamples. -/

@[expose] public section
namespace OAI.NumberTheory.Vojta.Geometry

open Filter IntermediateField Module Polynomial
open OAI.NumberTheory.Transcendence.Arith
open Ultrafield

theorem image_transcendental_of_positive_height {ι E : Type} [Field E] [CharZero E]
    {u : Ultrafilter ι} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {H : ι → ℝ} (hH : Tendsto H u atTop) (phi : E →+* Ultrafield u F)
    (L : IntermediateField ℚ E)
    (hs : ∀ y : L, smallHeight H (phi y))
    {x : E} {alpha : ℝ} (ha : 0 < alpha)
    (hx : ∀ᶠ i in u, alpha * H i ≤ height (rep (phi x) i)) :
    Transcendental L x := by
  intro hAlg
  obtain ⟨p,hp,hr⟩ := hAlg
  let pE := p.map (algebraMap L E)
  let pU := pE.map phi
  have hpE : pE ≠ 0 := Polynomial.map_ne_zero hp
  have hpU : pU ≠ 0 := Polynomial.map_ne_zero hpE
  have hrE : pE.IsRoot x := by
    change (p.map (algebraMap L E)).eval x = 0
    simpa only [aeval_def, eval₂_eq_eval_map] using hr
  have hrU : pU.IsRoot (phi x) := by
    change (pE.map phi).eval (phi x) = 0
    rw [eval_map_apply, hrE, map_zero]
  have hsU (j : ℕ) (_ : j ∈ pU.support) : smallHeight H (pU.coeff j) := by
    change smallHeight H ((pE.map phi).coeff j)
    rw [coeff_map]
    change smallHeight H (phi ((p.map (algebraMap L E)).coeff j))
    rw [coeff_map]
    exact hs (p.coeff j)
  have hsmall := smallHeight_of_root hH pU hpU hsU hrU (alpha/2) (by positivity)
  have hfalse : ∀ᶠ _i : ι in (u : Filter ι), False := by
    filter_upwards [hx,hsmall,hH.eventually (eventually_ge_atTop (1 : ℝ))] with i hi hj hk
    have hpos : 0 < alpha * H i := mul_pos ha (by linarith)
    linarith
  exact hfalse.exists.choose_spec

theorem moving_arithmetic_from_sequences
    {ι : Type} {u : Ultrafilter ι} {F : ι → Type}
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (hdeg : ∃ r, ∀ i, Module.finrank ℚ (F i) ≤ r)
    {H : ι → ℝ} (hH : Tendsto H u atTop)
    {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    (beta : ∀ i, A → F i) (x : ∀ i, F i)
    (hBeta : ∀ j eps, 0 < eps → ∀ᶠ i in u, height (beta i j) ≤ eps * H i)
    {alpha : ℝ} (ha : 0 < alpha)
    (hLarge : ∀ᶠ i in u, alpha * H i ≤ height (x i))
    (hUpper : ∃ C, ∀ᶠ i in u, height (x i) ≤ C * H i)
    (hDistinct : ∀ᶠ i in u, Function.Injective (beta i))
    (hxne : ∀ᶠ i in u, ∀ j, x i ≠ beta i j)
    (hint : ∀ᶠ i in u, ∀ j, IsIntegral ℤ (beta i j))
    (P : ι → Finset Nat.Primes)
    (hmarked : ∀ᶠ i in u, ∀ (w : FinPlace (F i)) j,
      w.abv (x i-beta i j) ≠ 1 → w.resPrime ∈ P i)
    {eps : ℝ} (heps : 0 < eps) :
    ∃ (n : ℕ) (idx : Fin n → A), ∀ᶠ i in u,
      ((Fintype.card A - 1 : ℕ) : ℝ) * height (x i) ≤
      Real.log |NumberField.discr (F i)| / Module.finrank ℚ (F i) + eps * H i +
      (∑ p ∈ P i, Real.log (p.val : ℝ)) + (∑ j, height (beta i (idx j))) +
      2 * ((Fintype.card A - 1 : ℕ) : ℝ) * Real.log 2 +
      (∑ j, height (beta i j)) + ∑ j, ∑ l, height (beta i l-beta i j) := by
  classical
  let U := Ultrafield u F
  let r (j : A) : U := mk (u := u) (fun i => beta i j)
  let q : U := mk (u := u) x
  let G : Set U := insert q (Set.range r)
  let E := adjoin ℚ G
  let phi : E →+* U := E.subtype
  let rE (j : A) : E := ⟨r j, subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨j,rfl⟩)⟩
  let qE : E := ⟨q, subset_adjoin _ _ (Set.mem_insert _ _)⟩
  let ev (y : E) := rep (phi y)
  have hGfin : G.Finite := (Set.finite_range r).insert _
  letI : Algebra.EssFiniteType ℚ E := essFiniteType_iff.mpr (fg_adjoin_of_finite hGfin)
  have he : ArithmeticJacobian.IsEval u ev := rep_isEval u phi
  have hqrep : ∀ᶠ i in u, ev qE i = x i := eventually_rep_mk u x
  have hrrep : ∀ᶠ i in u, ∀ j, ev (rE j) i = beta i j :=
    eventually_all.mpr fun j => eventually_rep_mk u (fun i => beta i j)
  have hh : ∀ y : E, ∃ C, ∀ᶠ i in u, height (ev y i) ≤ C * H i := by
    intro y
    refine rep_height_of_adjoin hH G ?_ y
    intro s hs
    rcases Set.mem_insert_iff.mp hs with rfl | h
    · obtain ⟨C,hC⟩ := hUpper
      refine ⟨C,?_⟩
      filter_upwards [hC,hqrep] with i hi hr
      change height (ev qE i) ≤ C * H i
      rw [hr]
      exact hi
    · obtain ⟨j,rfl⟩ := h
      refine ⟨1,?_⟩
      filter_upwards [hBeta j 1 (by norm_num),hrrep] with i hi hr
      change height (ev (rE j) i) ≤ 1 * H i
      rw [hr j]
      exact hi
  let S : Set E := Set.range rE
  let L := adjoin ℚ S
  let Small := smallHeightField (F := F) hH
  let T : Subfield E := Small.comap phi
  have hq (q : ℚ) : algebraMap ℚ E q ∈ T := by
    change (q : E) ∈ T
    rw [← map_ratCast T.subtype]
    exact (q : T).property
  have hSsub : S ⊆ T := by
    rintro _ ⟨j,rfl⟩
    change r j ∈ Small
    exact (mem_smallHeightField (hH := hH)).mpr ((smallHeight_mk (fun i => beta i j)).mpr (hBeta j))
  have hLsub : L ≤ T.toIntermediateField hq := adjoin_le_iff.mpr hSsub
  have hLsmall (y : L) : smallHeight H (phi y) := by
    have hy := hLsub y.property
    change phi (y : E) ∈ Small at hy
    exact (mem_smallHeightField (hH := hH)).mp hy
  have hqLarge : ∀ᶠ i in u, alpha * H i ≤ height (ev qE i) := by
    filter_upwards [hqrep,hLarge] with i hi hj
    rw [hi]
    exact hj
  have htrans : Transcendental L qE :=
    image_transcendental_of_positive_height hH phi L hLsmall ha hqLarge
  have hgen : adjoin ℚ (insert qE S) = ⊤ := by
    apply top_unique
    intro y _
    let M := adjoin ℚ (insert qE S)
    have hle : E ≤ M.map E.val := by
      refine adjoin_le_iff.mpr ?_
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | h
      · exact ⟨qE,subset_adjoin _ _ (Set.mem_insert _ _),rfl⟩
      · obtain ⟨j,rfl⟩ := h
        exact ⟨rE j,subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨j,rfl⟩),rfl⟩
    obtain ⟨w,hw,hwy⟩ := hle y.property
    exact (Subtype.ext hwy) ▸ hw
  have hrdist : Function.Injective rE := by
    intro j l h
    by_contra hn
    have hu : r j = r l := congrArg phi h
    have heq := mk_eq_mk.mp hu
    have hfalse : ∀ᶠ _i : ι in (u : Filter ι), False := by
      filter_upwards [heq,hDistinct] with i hi hj
      exact hn (hj hi)
    exact hfalse.exists.choose_spec
  have hqne : ∀ j, qE ≠ rE j := by
    intro j h
    have hu : q = r j := congrArg phi h
    have heq := mk_eq_mk.mp hu
    have hfalse : ∀ᶠ _i : ι in (u : Filter ι), False := by
      filter_upwards [heq,hxne] with i hi hj
      exact hj j hi
    exact hfalse.exists.choose_spec
  obtain ⟨n,b,basis,hbS,hb0,hJac⟩ := exists_moving_chart_basis S (Set.finite_range rE) qE htrans hgen
  choose idx hidx using hbS
  have hbrep : ∀ᶠ i in u, ∀ j, ev (b j) i = beta i (idx j) := by
    filter_upwards [hrrep] with i hi
    intro j
    rw [← hidx j]
    exact hi (idx j)
  have hintb : ∀ᶠ i in u, ∀ j, IsIntegral ℤ (ev (b j) i) := by
    filter_upwards [hint,hbrep] with i hi hb
    intro j
    rw [hb j]
    exact hi (idx j)
  have hmark' : ∀ᶠ i in u, ∀ (w : FinPlace (F i)) j,
      w.abv (ev qE i-ev (rE j) i) ≠ 1 → w.resPrime ∈ P i := by
    filter_upwards [hmarked,hqrep,hrrep] with i hm hq hr
    intro w j h
    exact hm w j (by simpa only [hq,hr j] using h)
  have hJ := ArithmeticJacobian.eventually_moving_arithmetic he hdeg hH hh rE qE
    hrdist hqne b hb0 basis (fun j => hJac (rE j) ⟨j,rfl⟩) heps P hintb hmark'
  refine ⟨n,idx,?_⟩
  filter_upwards [hJ,hqrep,hrrep,hbrep] with i hi hq hr hb
  simpa only [hq,hr,hb] using hi

#print axioms image_transcendental_of_positive_height
#print axioms moving_arithmetic_from_sequences

end OAI.NumberTheory.Vojta.Geometry
