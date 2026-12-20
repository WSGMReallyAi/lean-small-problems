module
public import LeanSmallProblems.BlackHoles.ChargeThermodynamics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Slow rotation in the axion-free composite theory

Use t = 1/r and h = r₀ > 0. A fraction p of the fields have the same
charge magnitude e, with e² = q (h+q), and the remaining fields vanish.
The metric shift and the magnetic potential are normalized per unit J.
See notes/slow-rotation.md for the reduction of the field equations.
-/

@[expose] public section
noncomputable section
namespace SlowRotation
open MeasureTheory Set

def d (p h q : ℝ) := 3 * h + (4 * p + 2) * q
def C (p q t : ℝ) := (1 + q * t) ^ (4 * p)
def A (p q t : ℝ) := (1 + q * t) ^ 2 / C p q t
def K (p h q t : ℝ) := t ^ 2 * (1 - h * t) * A p q t
def b (p h q e t : ℝ) := 6 * e * t / (d p h q * (1 + q * t))
def flux (p h q e t : ℝ) := 6 * e * t ^ 2 * (1 - h * t) / (d p h q * C p q t)
def drag (p h q e t : ℝ) := t ^ 2 / C p q t * (6 - 4 * p * e * b p h q e t)
def omega (p h q e t : ℝ) := ∫ u in (0:ℝ)..t, drag p h q e u

/-- Comparison function whose horizon value is the thermal prediction when B=0. -/
def comparison (p q t : ℝ) := 2 * t ^ 3 / C p q t
def weight (p q t : ℝ) := t ^ 3 / ((1 + q * t) * C p q t)
def coeff (p h q : ℝ) := 8 * p * q ^ 2 * (4 * p - 1) / d p h q

variable {p h q e t : ℝ}

theorem C_deriv (p : ℝ) (hu : 0 < 1 + q * t) :
    HasDerivAt (C p q) (4 * p * q * C p q t / (1 + q * t)) t := by
  have ht := ((hasDerivAt_id' t).const_mul q).const_add 1
  convert ht.rpow_const (p := 4 * p) (.inl hu.ne') using 1
  · rfl
  unfold C
  rw [Real.rpow_sub_one hu.ne']
  ring

theorem b_deriv (e : ℝ) (hd : 0 < d p h q) (hu : 0 < 1 + q * t) :
    HasDerivAt (b p h q e) (6 * e / (d p h q * (1 + q * t) ^ 2)) t := by
  have ht := ((hasDerivAt_id' t).const_mul q).const_add 1
  convert ((hasDerivAt_id' t).const_mul (6 * e)).fun_div (ht.const_mul (d p h q))
    (mul_pos hd hu).ne' using 1
  · rfl
  field_simp
  ring

theorem b_flux (e : ℝ) (hd : 0 < d p h q) (hu : 0 < 1 + q * t) :
    K p h q t * deriv (b p h q e) t = flux p h q e t := by
  rw [(b_deriv e hd hu).deriv]
  have hf : 0 < C p q t := Real.rpow_pos_of_pos hu _
  unfold K A flux
  generalize 1 + q * t = u at hu ⊢
  field_simp

theorem maxwell (hd : 0 < d p h q) (hu : 0 < 1 + q * t) (he : e ^ 2 = q * (h + q)) :
    HasDerivAt (flux p h q e)
      (2 * A p q t * b p h q e t - e * drag p h q e t) t := by
  have hf := Real.rpow_pos_of_pos hu (4 * p)
  change 0 < C p q t at hf
  have hn := ((hasDerivAt_id' t).fun_pow 2).const_mul (6 * e)
  have hl := ((hasDerivAt_id' t).const_mul h).const_sub 1
  convert (hn.fun_mul hl).fun_div ((C_deriv p hu).const_mul (d p h q))
    (mul_pos hd hf).ne' using 1
  · rfl
  unfold A drag b
  norm_num
  field_simp
  unfold d
  ring_nf
  grind

theorem drag_cont (p h q e : ℝ) (hu : 0 < 1 + q * t) (hd : 0 < d p h q) :
    ContinuousAt (drag p h q e) t := by
  have hf : 0 < C p q t := Real.rpow_pos_of_pos hu _
  exact ((continuousAt_id.pow 2).div (C_deriv p hu).continuousAt hf.ne').mul
    (continuousAt_const.sub (continuousAt_const.mul (b_deriv e hd hu).continuousAt))

theorem einstein (e : ℝ) (hq : 0 ≤ q) (ht : 0 ≤ t) (hd : 0 < d p h q) :
    HasDerivAt (omega p h q e) (drag p h q e t) t := by
  have hs : IsOpen {u : ℝ | 0 < 1 + q * u} := isOpen_lt continuous_const (by fun_prop)
  have hh (u : ℝ) (hu : u ∈ {u : ℝ | 0 < 1 + q * u}) :=
    drag_cont p h q e (t := u) hu hd
  refine intervalIntegral.integral_hasDerivAt_right ?_
    (ContinuousAt.stronglyMeasurableAtFilter hs hh t (show 0 < 1 + q * t by positivity))
    (drag_cont p h q e (by positivity) hd)
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ht]
  intro u hu
  have := hu.1
  exact (drag_cont p h q e (by positivity) hd).continuousWithinAt

theorem difference_deriv (hd : 0 < d p h q) (hu : 0 < 1 + q * t)
    (he : e ^ 2 = q * (h + q)) :
    HasDerivAt (comparison p q) (drag p h q e t - coeff p h q * weight p q t) t := by
  have hf : 0 < C p q t := Real.rpow_pos_of_pos hu _
  convert (((hasDerivAt_id' t).fun_pow 3).const_mul 2).fun_div
    (C_deriv p hu) hf.ne' using 1
  · rfl
  unfold drag b coeff weight
  norm_num
  field_simp
  unfold d
  ring_nf
  grind

theorem gap (hp : 0 < p) (hh : 0 < h) (hq : 0 < q)
    (he : e ^ 2 = q * (h + q)) :
    ∃ I : ℝ, 0 < I ∧ omega p h q e h⁻¹ - comparison p q h⁻¹ =
      (4 * p - 1) * I := by
  have hd : 0 < d p h q := by unfold d; positivity
  have ht := inv_pos.mpr hh
  have hw : ContinuousOn (weight p q) (Icc 0 h⁻¹) := by
    intro u hu
    have := hu.1
    have h1 : 0 < 1 + q * u := by positivity
    have h2 : 0 < C p q u := Real.rpow_pos_of_pos h1 _
    have h3 := (C_deriv p h1).continuousAt
    apply ContinuousAt.continuousWithinAt
    unfold weight
    fun_prop (disch := positivity)
  have hw' : 0 < ∫ u in (0:ℝ)..h⁻¹, weight p q u := by
    apply intervalIntegral.integral_pos ht hw
    · intro u hu
      have := hu.1
      unfold weight C
      positivity
    · exact ⟨h⁻¹, ⟨ht.le, le_rfl⟩, by unfold weight C; positivity⟩
  have hdc : IntervalIntegrable (drag p h q e) volume 0 h⁻¹ := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.le]
    intro u hu
    have := hu.1
    exact (drag_cont p h q e (by positivity) hd).continuousWithinAt
  have hwc : IntervalIntegrable (fun u => coeff p h q * weight p q u) volume 0 h⁻¹ := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.le]
    exact continuousOn_const.mul hw
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := comparison p q) (f' := fun t => drag p h q e t - coeff p h q * weight p q t)
    (fun u hu => difference_deriv hd (by
      rw [uIcc_of_le ht.le] at hu
      have := hu.1
      positivity) he) (hdc.sub hwc)
  rw [intervalIntegral.integral_sub hdc hwc, intervalIntegral.integral_const_mul,
    show comparison p q 0 = 0 by simp [comparison]] at hft
  refine ⟨8 * p * q ^ 2 / d p h q * (∫ u in (0:ℝ)..h⁻¹, weight p q u), by positivity, ?_⟩
  unfold omega
  unfold coeff at hft
  linear_combination hft

theorem criterion (hp : 0 < p) (hh : 0 < h) (hq : 0 < q)
    (he : e ^ 2 = q * (h + q)) :
    (omega p h q e h⁻¹ = comparison p q h⁻¹ ↔ 4 * p = 1) ∧
    (omega p h q e h⁻¹ < comparison p q h⁻¹ ↔ 4 * p < 1) ∧
    (comparison p q h⁻¹ < omega p h q e h⁻¹ ↔ 1 < 4 * p) := by
  obtain ⟨I, hi, hi'⟩ := gap hp hh hq he
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_eq_zero, hi', mul_eq_zero, or_iff_left hi.ne', sub_eq_zero]
  · rw [← sub_neg, hi']
    constructor <;> intro hlt <;> nlinarith
  · rw [← sub_pos, hi', mul_pos_iff_of_pos_right hi, sub_pos]

theorem count {s n : ℕ} (hs : 0 < s) (hsn : s < n) (hh : 0 < h) (hq : 0 < q)
    (he : e ^ 2 = q * (h + q)) :
    omega (s / (n : ℝ)) h q e h⁻¹ = comparison (s / (n : ℝ)) q h⁻¹ ↔ 4 * s = n := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast hs.trans hsn
  rw [(criterion (by positivity) hh hq he).1, ← mul_div_assoc, div_eq_iff hn.ne', one_mul]
  norm_cast

open ManyChargeHeat Filter Topology
variable {ι : Type*} [Fintype ι]

/-- First law at fixed reference m = 1. Here x = S/π and theta = 4π T. -/
def thermal (D : Data ι) (J : ℝ) :=
  -(D.theta J 1 / 4) * deriv (fun j => D.entropy j 1) J

theorem thermal_eq (D : Data ι) {J : ℝ} (hj : J ^ 2 < D.H 1 ^ 2) :
    thermal D J = J / (D.H 1 * D.entropy J 1) := by
  have hr : 0 < D.root J 1 := Real.sqrt_pos.mpr (sub_pos.mpr hj)
  have hh := D.H_pos
  have hd : HasDerivAt (fun j => D.entropy j 1) (-(2 * J) / D.root J 1) J := by
    have h1 := ((hasDerivAt_id' J).fun_pow 2).const_sub (D.H 1 ^ 2)
    convert ((h1.sqrt (sub_pos.mpr hj).ne').const_add (D.L 1)).const_mul 2 using 1
    · rfl
    simp [ManyChargeHeat.Data.root]
    ring
  rw [thermal, hd.deriv, ManyChargeHeat.Data.theta]
  have hs : 0 < D.entropy J 1 := by
    have hl : 0 ≤ D.L 1 := by rw [D.L_one]; positivity
    unfold ManyChargeHeat.Data.entropy
    positivity
  field_simp
  ring

theorem thermal_slope (D : Data ι) :
    HasDerivAt (thermal D) (1 / (4 * D.A ^ 2 * (D.A ^ 2 - D.B ^ 2))) 0 := by
  have hh := D.H_pos
  have h0 : (0 : ℝ) ^ 2 < D.H 1 ^ 2 := by nlinarith
  have he : D.entropy 0 1 = 4 * D.A ^ 2 := by
    rw [D.entropy_one (c := 1) zero_le_one (by ring)]
    unfold ManyChargeHeat.Data.F
    ring
  have hr : 0 < D.entropy 0 1 := by rw [he]; have := D.Apos; positivity
  have h1 := ((hasDerivAt_id' (0:ℝ)).fun_pow 2).const_sub (D.H 1 ^ 2)
  have h2 := ((h1.sqrt (sub_pos.mpr h0).ne').const_add (D.L 1)).const_mul 2
  have h3 := (hasDerivAt_id' (0:ℝ)).fun_div (h2.const_mul (D.H 1)) (mul_pos hh hr).ne'
  have h4 := h3.congr_of_eventuallyEq (f₁ := thermal D) (by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hh) hh] with J hJ
    exact thermal_eq D (by nlinarith [mul_pos (sub_pos.mpr hJ.1) (sub_pos.mpr hJ.2)]))
  convert h4 using 1
  change _ = (1 * (D.H 1 * D.entropy 0 1) - 0 * _) / (D.H 1 * D.entropy 0 1) ^ 2
  rw [zero_mul, sub_zero, one_mul, show D.H 1 * D.entropy 0 1 / (D.H 1 * D.entropy 0 1) ^ 2 =
      1 / (D.H 1 * D.entropy 0 1) by field_simp]
  rw [he, D.H_one]
  ring

/-- The m=1 normalization is h=2. A nonempty inactive sector forces B=0. -/
theorem block_slope (D : Data ι) (hq : 0 < q)
    (ha : D.A = (1 + q / 2) ^ p) (hb : D.B = 0) :
    deriv (thermal D) 0 = comparison p q (2:ℝ)⁻¹ := by
  rw [(thermal_slope D).deriv, ha, hb]
  unfold comparison C
  rw [show 1 + q * (2:ℝ)⁻¹ = 1 + q / 2 by ring, mul_comm (4:ℝ) p,
    show p * 4 = p * ((4:ℕ) : ℝ) by norm_num,
    Real.rpow_mul_natCast (by positivity)]
  ring

open Finset

/-- With m=1 and h=2, match the previous thermal model and the slow-rotation
solution on a nonempty proper block of equally charged fields. -/
theorem compatibility [Nonempty ι] [DecidableEq ι] (S : Finset ι)
    (hs : 0 < S.card) (hsn : S.card < Fintype.card ι)
    (hq : 0 < q) (he : e ^ 2 = q * (2 + q)) :
    let Q := fun i : ι => if i ∈ S then e else 0
    let p := (S.card : ℝ) / Fintype.card ι
    omega p 2 q e (2:ℝ)⁻¹ = deriv (thermal (charges Q)) 0 ↔
      4 * S.card = Fintype.card ι := by
  let Q := fun i : ι => if i ∈ S then e else 0
  let D := charges Q
  have hx (i : ι) : D.X i = if i ∈ S then 1 + q / 2 else 1 := by
    dsimp [D, charges, Q]
    split
    · rw [he, show 1 + q * (2 + q) = (1 + q) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      ring
    · norm_num
  have hw (i : ι) : D.p i = (Fintype.card ι : ℝ)⁻¹ := rfl
  have ha : D.A = (1 + q / 2) ^ ((S.card : ℝ) / Fintype.card ι) := by
    unfold Data.A
    rw [← prod_subset (subset_univ S) (fun i _ hi => by
      rw [hx]; simp [hi])]
    rw [prod_congr (s₂ := S) (g := fun _ => (1 + q / 2) ^ (Fintype.card ι : ℝ)⁻¹)
      rfl (fun i hi => by rw [hx, hw]; simp [hi]), prod_const]
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    ring
  have hb : D.B = 0 := by
    obtain ⟨i, hi, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show S.card < (univ : Finset ι).card by simpa using hsn)
    unfold Data.B
    apply prod_eq_zero hi
    rw [hx, ite_eq_right hn, sub_self, Real.zero_rpow (D.hp i).ne']
  dsimp only
  rw [block_slope D hq ha hb]
  exact count hs hsn (by norm_num) hq he


/-- Nondecreasing vector with s copies of q at the right and zeros elsewhere. -/
def step {n : ℕ} (s : ℕ) (q : ℝ) (i : Fin n) := if n ≤ i.val + s then q else 0

/-- Continuity in the charges is an explicit hypothesis. Every intermediate
gap occurs with distinct, strictly positive charges, even when the endpoint
configurations contain zeros and repeated values. -/
theorem interior_gap {n : ℕ} (hq : 0 < q) (G : (Fin n → ℝ) → ℝ)
    (hc : ContinuousOn G {Q | ∀ i, 0 ≤ Q i}) (a b : ℕ) {r : ℝ}
    (ha : G (step a q) < r) (hb : r < G (step b q)) :
    ∃ Q : Fin n → ℝ, (∀ i, 0 < Q i) ∧ StrictMono Q ∧ G Q = r := by
  let f := fun (s : ℝ) (i : Fin n) =>
    (1 - s) * step a q i + s * step b q i + s * (1 - s) * (i.val + 1 : ℝ)
  have hp (k : ℕ) (i : Fin n) : 0 ≤ step k q i := by unfold step; split <;> linarith
  have hm (k : ℕ) : Monotone (step (n := n) k q) := by
    intro i j hij
    unfold step
    split_ifs <;> first | linarith | omega
  have hf : ContinuousOn (G ∘ f) (Icc 0 1) := by
    apply hc.comp (by unfold f; fun_prop)
    intro s hs i
    have := hs.1
    have := sub_nonneg.mpr hs.2
    have := hp a i
    have := hp b i
    unfold f
    positivity
  have h0 : (G ∘ f) 0 < r := by simpa [Function.comp, f] using ha
  have h1 : r < (G ∘ f) 1 := by simpa [Function.comp, f] using hb
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hf
    (show r ∈ Set.Icc _ _ from ⟨h0.le, h1.le⟩)
  have hs0 : 0 < s := hs.1.lt_of_ne (by rintro rfl; exact h0.ne he)
  have hs1 : s < 1 := hs.2.lt_of_ne (by rintro rfl; exact h1.ne he.symm)
  have hl := sub_pos.mpr hs1
  refine ⟨f s, ?_, ?_, he⟩
  · intro i
    have := hp a i
    have := hp b i
    unfold f
    positivity
  · intro i j hij
    exact add_lt_add_of_le_of_lt (add_le_add
      (mul_le_mul_of_nonneg_left (hm a hij.le) hl.le)
      (mul_le_mul_of_nonneg_left (hm b hij.le) hs0.le))
      (mul_lt_mul_of_pos_left (add_lt_add_left
        (show (i.val : ℝ) < j.val by exact_mod_cast hij) _) (by positivity))



/-- For n ≥ 5 the slopes cross, even among strictly ordered, nonzero charges.
G is the difference of the two slopes as a function of the static parameters.
The two block values and continuity are the required physical inputs. -/
theorem crossing {n : ℕ} (hn : 5 ≤ n) (hh : 0 < h) (hq : 0 < q)
    (he : e ^ 2 = q * (h + q)) (G : (Fin n → ℝ) → ℝ)
    (hc : ContinuousOn G {Q | ∀ i, 0 ≤ Q i})
    (hG : ∀ s : ℕ, 0 < s → s < n →
      G (step s q) = omega (s / (n : ℝ)) h q e h⁻¹ - comparison (s / (n : ℝ)) q h⁻¹) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, |r| < ε →
      ∃ Q : Fin n → ℝ, (∀ i, 0 < Q i) ∧ StrictMono Q ∧ G Q = r := by
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have h1 : G (step 1 q) < 0 := by
    rw [hG 1 (by omega) (by omega), sub_neg]
    apply (criterion (by positivity) hh hq he).2.1.mpr
    rw [← mul_div_assoc, div_lt_iff₀ hn0]
    norm_num
    linarith
  have h2 : 0 < G (step (n - 1) q) := by
    have := show (0:ℝ) < ↑(n - 1) by exact_mod_cast (show 0 < n - 1 by omega)
    rw [hG (n - 1) (by omega) (by omega), sub_pos]
    apply (criterion (by positivity) hh hq he).2.2.mpr
    rw [← mul_div_assoc, lt_div_iff₀ hn0, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    linarith
  refine ⟨min (-G (step 1 q)) (G (step (n-1) q)), lt_min (neg_pos.mpr h1) h2, ?_⟩
  intro r hr
  obtain ⟨ha, hb⟩ := lt_min_iff.mp hr
  exact interior_gap hq G hc 1 (n-1) (by linarith [neg_le_abs r]) (by linarith [le_abs_self r])


end SlowRotation
