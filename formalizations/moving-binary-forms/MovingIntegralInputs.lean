module
public import MovingUniform
public import MovingPrimeSupport
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int
public import Mathlib.RingTheory.Radical.NatInt

/-! The uniform theorem for integral polynomial value data. The
rational point height and prime radical are exact: the sole remaining
algebraic-geometric input is explicit control of the discriminant and
the heights of scaled integral roots. -/

@[expose] public section
namespace OAI.NumberTheory.Vojta.Geometry
open Filter Finset UniqueFactorizationMonoid
open OAI.NumberTheory.Transcendence.Arith

noncomputable def rationalLogHeight (q : ℚ) : ℝ :=
  Real.log ((max q.num.natAbs q.den : ℕ) : ℝ)

noncomputable def logRad (v : ℤ) : ℝ := Real.log ((radical v.natAbs : ℕ) : ℝ)

theorem rationalLogHeight_eq_height (q : ℚ) : rationalLogHeight q = height q := by
  rw [rationalLogHeight, height_eq, Rat.logHeight₁_eq_log_max]
  simp

theorem rationalLogHeight_nonneg (q : ℚ) : 0 ≤ rationalLogHeight q := by
  unfold rationalLogHeight
  apply Real.log_nonneg
  exact_mod_cast (show 1 ≤ max q.num.natAbs q.den from
    (Nat.one_le_iff_ne_zero.mpr q.den_ne_zero).trans (le_max_right _ _))

theorem logRad_nonneg (v : ℤ) : 0 ≤ logRad v := by
  unfold logRad
  exact Real.log_nonneg (by exact_mod_cast (Nat.radical_pos v.natAbs : 1 ≤ radical v.natAbs))

theorem logRad_mul_le (a v : ℤ) (ha : a ≠ 0) (hv : v ≠ 0) :
    logRad (a*v) ≤ logRad v + Real.log (a.natAbs : ℝ) := by
  have ha' := Int.natAbs_ne_zero.mpr ha
  have h : radical (a.natAbs * v.natAbs) ≤ a.natAbs * radical v.natAbs := by
    apply (Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _))
      (radical_mul_dvd (a := a.natAbs) (b := v.natAbs))).trans
    exact Nat.mul_le_mul_right _ (Nat.radical_le_self_iff.mpr ha')
  unfold logRad
  rw [Int.natAbs_mul, ← Real.log_mul (by positivity) (by exact_mod_cast ha')]
  rw [← Nat.cast_mul]
  exact Real.log_le_log (by positivity) (by exact_mod_cast (show _ ≤ _ from (by simpa [mul_comm] using h : radical (a.natAbs * v.natAbs) ≤ radical v.natAbs * a.natAbs)))

theorem logRad_mul_le_height (a v : ℤ) (ha : a ≠ 0) (hv : v ≠ 0) :
    logRad (a*v) ≤ logRad v + height (a : ℚ) := by
  apply (logRad_mul_le a v ha hv).trans
  rw [height_intCast]
  apply add_le_add_right
  apply Real.log_le_log (by exact_mod_cast Int.natAbs_pos.mpr ha)
  rw [Nat.cast_natAbs, Int.cast_abs, ← Int.norm_eq_abs]
  exact le_max_right _ _

theorem uniform_integral_root_data
    {X A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    {F : X → Type} [∀ s, Field (F s)] [∀ s, NumberField (F s)]
    (hdeg : ∃ r, ∀ s, Module.finrank ℚ (F s) ≤ r)
    (beta : ∀ s, A → F s) (a v : X → ℤ) (q : X → ℚ) (E : X → ℝ)
    (hE : ∀ s, 1 ≤ E s) (K : ℝ) (hK : 0 ≤ K)
    (ha : ∀ s, a s ≠ 0) (hv : ∀ s, v s ≠ 0)
    (hScale : ∀ s, height (a s : ℚ) ≤ K * E s)
    (hBeta : ∀ s j, height (beta s j) ≤ K * E s)
    (hDisc : ∀ s, Real.log |NumberField.discr (F s)| / Module.finrank ℚ (F s) ≤ K * E s)
    (hDistinct : ∀ s, Function.Injective (beta s))
    (hint : ∀ s j, IsIntegral ℤ (beta s j))
    (hN : ∀ s, ((q s).den : ℤ) ∣ v s)
    (hprod : ∀ s, ∏ j, ((a s : F s) * (q s : F s) - beta s j) =
      (a s : F s) ^ (Fintype.card A - 1) * (v s : F s) /
      ((q s).den : F s) ^ (Fintype.card A + 1))
    (eta : ℝ) (heta : 0 < eta) :
    ∃ C : ℝ, ∀ s, (((Fintype.card A - 1 : ℕ) : ℝ) - eta) *
       rationalLogHeight (q s) ≤ logRad (v s) + C * E s := by
  classical
  let x (s : X) : F s := (a s : F s) * (q s : F s)
  let P (s : X) := primeDivisorSet (a s * v s).natAbs
  have hxne (s : X) (j : A) : x s ≠ beta s j := by
    intro hj
    have h0 : ∏ j, (x s - beta s j) = 0 :=
      Finset.prod_eq_zero (mem_univ j) (sub_eq_zero.mpr hj)
    rw [show (∏ j, (x s - beta s j)) = _ from hprod s] at h0
    exact (div_ne_zero
      (mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.mpr (ha s))) (Int.cast_ne_zero.mpr (hv s)))
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr (q s).den_ne_zero))) h0
  have hxH (s : X) : height (x s) = height ((a s : ℚ) * q s) := by
    unfold x
    have hh := height_map (algebraMap ℚ (F s)) ((a s : ℚ) * q s)
    have hc : (algebraMap ℚ (F s)) (q s) = (q s : F s) := by
      rw [← Rat.num_div_den (q s)]
      simp only [map_div₀,map_intCast,map_natCast,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
    simpa only [map_mul,map_intCast,hc] using hh
  have hL (s : X) : rationalLogHeight (q s) - K * E s ≤ height (x s) := by
    rw [hxH, rationalLogHeight_eq_height]
    have h := height_div_le ((a s : ℚ) * q s) (a s : ℚ)
    rw [mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr (ha s))] at h
    linarith [hScale s]
  have hU (s : X) : height (x s) ≤ rationalLogHeight (q s) + K * E s := by
    rw [hxH, rationalLogHeight_eq_height]
    linarith [height_mul_le (a s : ℚ) (q s), hScale s]
  have hP' (s : X) : (∑ p ∈ P s, Real.log (p.val : ℝ)) ≤ logRad (v s) + K * E s := by
    unfold P
    rw [← log_radical_eq_primeDivisorSet_sum]
    change Real.log (((∏ p ∈ (a s * v s).natAbs.primeFactors, p) : ℕ) : ℝ) ≤ _
    rw [← Nat.radical_eq_prod_primeFactors]
    exact (logRad_mul_le_height (a s) (v s) (ha s) (hv s)).trans
      (add_le_add_right (hScale s) _)
  have hm (s : X) (w : FinPlace (F s)) (j : A) : w.abv (x s - beta s j) ≠ 1 → w.resPrime ∈ P s := by
    apply w.root_diff_nonunit_prime_marked (a s) (q s).num (q s).den (v s) (Fintype.card A) (x s) (beta s)
      (mul_ne_zero (ha s) (hv s)) (hN s) ?_ (hint s) ?_
    · unfold x
      have hh := congrArg (fun t : ℚ => (t : F s)) (Rat.num_div_den (q s)).symm
      simp only [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast] at hh
      rw [hh, Int.cast_natCast, mul_div_assoc]
    · simpa only [Int.cast_natCast] using hprod s
  exact uniform_moving_root hdeg beta x (rationalLogHeight ∘ q) E
    (logRad ∘ v) P (fun s => rationalLogHeight_nonneg (q s)) hE
    (fun s => logRad_nonneg (v s)) K hK hBeta hL hU hDisc hP' hDistinct hxne hint hm eta heta

#print axioms rationalLogHeight_eq_height
#print axioms logRad_mul_le
#print axioms uniform_integral_root_data
end OAI.NumberTheory.Vojta.Geometry
