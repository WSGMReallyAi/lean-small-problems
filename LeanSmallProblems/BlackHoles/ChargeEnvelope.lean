module
public import LeanSmallProblems.BlackHoles.ChargeThermodynamics

/-!
# Sharp lower envelope at fixed normalized temperature for n ≥ 2 charge slots

The upper boundary is Kerr. The lower boundary at every positive normalized
temperature has one charge slot active and no spin. The proof works uniformly
in n and uses no sampling.
-/

@[expose] public section
noncomputable section
namespace ManyChargeHeat
open Finset RotatingHeat

variable {ι : Type*} [Fintype ι] {n : ℕ} {u v c z : ℝ}

def cost (x : ℝ) := 1 - (2 * x - 1)⁻¹

theorem cost_mul (hu : 1 ≤ u) (hv : 1 ≤ v) :
    cost (u * v) ≤ cost u + cost v := by
  have h1 : 0 < 2 * u - 1 := by linarith
  have h2 : 0 < 2 * v - 1 := by linarith
  have h3 : 0 < 2 * (u * v) - 1 := by nlinarith
  have hh : u * (2 * v - 1) ≤ (2 * u - 1) * (2 * (u * v) - 1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 2 * (u * v) - 1 by linarith)]
  have h3' : 0 < 2 * u * v - 1 := by linarith
  unfold cost
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hv)]

omit [Fintype ι] in
theorem cost_prod (X : ι → ℝ) (hx : ∀ i, 1 ≤ X i) (S : Finset ι) :
    cost (∏ i ∈ S, X i) ≤ ∑ i ∈ S, cost (X i) := by
  classical
  induction S using Finset.induction_on with
  | empty => norm_num [cost]
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    exact (cost_mul (hx i) (one_le_prod₀ (fun j _ => hx j))).trans
      (add_le_add le_rfl ih)

def denom (n : ℕ) (u : ℝ) := (n : ℝ) * (2 - u) - 2 * (1 - u)
def excess (n : ℕ) (u : ℝ) := 2 * (1 - u) / denom n u
def lower (n : ℕ) (z : ℝ) := z * (1 + excess n (z ^ n) / 2)

theorem denom_ge (hn : 2 ≤ n) (hu : u ≤ 1) : (n : ℝ) ≤ denom n u := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold denom
  nlinarith

theorem excess_le (hn : 2 ≤ n) (hu : 0 ≤ u) (hu' : u ≤ 1) : excess n u ≤ 1 := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hd := denom_ge hn hu'
  exact (div_le_one (by linarith : 0 < denom n u)).mpr (by linarith)

theorem excess_compare (hn : 2 ≤ n) (_hu : 0 ≤ u) (hu' : u ≤ 1) (hv : v ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (he : c ^ n * u ≤ v) :
    excess n v ≤ excess n u + 2 * (1 - c) := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hd := denom_ge hn hu'
  have hd' := denom_ge hn hv
  have hpow (m : ℕ) : 1 - c ^ m ≤ m * (1 - c) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Nat.cast_succ]
      nlinarith [mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hc hc' (n := m)))
        (sub_nonneg.mpr hc')]
  have hdiff : u - v ≤ (n : ℝ) * (1 - c) := by
    nlinarith [hpow n, mul_nonneg (sub_nonneg.mpr hu')
      (sub_nonneg.mpr (pow_le_one₀ hc hc' (n := n)))]
  have hp : 0 < denom n u := by linarith
  have hp' : 0 < denom n v := by linarith
  have hid : excess n v - excess n u =
      2 * n * (u - v) / (denom n v * denom n u) := by
    unfold excess
    field_simp
    unfold denom
    ring
  rw [← sub_le_iff_le_add', hid, div_le_iff₀ (by positivity)]
  have hh := mul_le_mul hd' hd (by linarith) hp'.le
  linarith only [mul_le_mul_of_nonneg_left hdiff (by linarith : 0 ≤ (n:ℝ)),
    mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hc')]

theorem fraction (hn : 2 ≤ n) (hu : u ≤ 1) :
    1 + excess n u = (n : ℝ) * (2 - u) / denom n u := by
  have hp : 0 < denom n u := lt_of_lt_of_le (by exact_mod_cast (show 0 < n by omega))
    (denom_ge hn hu)
  unfold excess
  field_simp
  unfold denom
  ring

namespace Data
variable (D : Data ι)

/-- Concentrating all charge in one factor gives the largest g at fixed A. -/
theorem concentration (hn : 2 ≤ n) (hw : ∀ i, D.p i = (n : ℝ)⁻¹) :
    1 + excess n (D.A⁻¹ ^ n) ≤ 1 / D.g := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ) < n := by linarith
  have hA : 1 ≤ D.A := by linarith [D.sep, D.Bnonneg]
  have hh : 1 ≤ D.A ^ n := one_le_pow₀ hA
  have hu : D.A⁻¹ ^ n ≤ 1 := by rw [inv_pow]; exact inv_le_one_of_one_le₀ hh
  have he : D.A ^ n = ∏ i, D.X i := by
    unfold A
    rw [← prod_pow]
    refine prod_congr rfl fun i _ => ?_
    rw [hw, Real.rpow_inv_natCast_pow (D.pos i).le (by omega)]
  have hs : cost (D.A ^ n) ≤ n * (1 - D.g) := by
    rw [he]
    refine (cost_prod D.X D.one univ).trans_eq ?_
    conv => rhs; rw [← D.total, g]
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hw]
    unfold cost
    field_simp
  have hcost : cost (D.A ^ n) = 2 * (1 - D.A⁻¹ ^ n) / (2 - D.A⁻¹ ^ n) := by
    have hp : 0 < 2 * D.A ^ n - 1 := by linarith
    have ha : 0 < D.A ^ n := by linarith
    unfold cost
    rw [inv_pow]
    field_simp
    ring
  rw [hcost, div_le_iff₀ (by linarith)] at hs
  have hd : 0 < denom n (D.A⁻¹ ^ n) := h0.trans_le (denom_ge hn hu)
  rw [fraction hn hu, div_le_div_iff₀ hd D.g_bounds.1]
  unfold denom
  linarith

theorem lower_bound (hn : 2 ≤ n) (hw : ∀ i, D.p i = (n : ℝ)⁻¹)
    (hc : 0 ≤ c) (hc' : c ≤ 1) :
    lower n (D.zeta c) ≤ D.response c := by
  have ha := D.Apos
  have ha' : 1 ≤ D.A := by linarith [D.sep, D.Bnonneg]
  have hf := D.Fpos hc hc'
  have hr := Real.sqrt_pos.mpr hf
  have hs : √(D.F c) ≤ 2 * D.A := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    unfold F
    linarith only [mul_nonneg (sub_nonneg.mpr hc') D.gap.le]
  have hle : c * D.A⁻¹ ≤ D.zeta c := by
    unfold zeta
    rw [← div_eq_mul_inv, div_le_div_iff₀ ha hr]
    nlinarith
  have hu := pow_le_one₀ (inv_pos.mpr ha).le (inv_le_one_of_one_le₀ ha') (n := n)
  have hZ := D.main hc hc'
  have hz := pow_le_one₀ hZ.1 hZ.2.1 (n := n)
  have he := excess_compare hn (by positivity) hu hz hc hc'
    (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hle n)
  have ht := excess_le hn (by positivity) hu
  have hg := D.concentration hn hw
  have hL : 1 ≤ (D.A ^ 2 + D.B ^ 2) / (D.A ^ 2 - D.B ^ 2) :=
    (one_le_div D.gap).mpr (by nlinarith)
  unfold lower response
  rw [show D.zeta c * (1 + excess n (D.zeta c ^ n) / 2) =
    (2 * c * (1 + excess n (D.zeta c ^ n) / 2)) / √(D.F c) by
      rw [← div_mul_eq_mul_div]; rfl]
  rw [div_le_div_iff_of_pos_right hr, show c ^ 2 / D.g = c ^ 2 * (1 / D.g) by ring]
  linarith only [mul_le_mul_of_nonneg_left he hc,
    mul_le_mul_of_nonneg_left hg (sq_nonneg c),
    mul_le_mul_of_nonneg_left ht (mul_nonneg hc (sub_nonneg.mpr hc')),
    mul_nonneg (show 0 ≤ 1 - c ^ 2 by nlinarith) (sub_nonneg.mpr hL), sq_nonneg (1 - c)]

end Data

theorem single [Nonempty ι] (hn : 2 ≤ Fintype.card ι) (i₀ : ι) (hu : 1 ≤ u) :
    ∃ Q : ι → ℝ, (charges Q).A = u ∧ (charges Q).B = 0 ∧
      1 / (charges Q).g = 1 + excess (Fintype.card ι) (u⁻¹ ^ Fintype.card ι) := by
  classical
  let n := Fintype.card ι
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hu' : 0 < u := by linarith
  have hr : 1 ≤ u ^ n := one_le_pow₀ hu
  let Q : ι → ℝ := fun i => if i = i₀ then √(4 * u ^ n * (u ^ n - 1)) else 0
  let D := charges Q
  have hX : D.X i₀ = u ^ n := by
    have hp : 0 ≤ 4 * u ^ n * (u ^ n - 1) := by
      have := sub_nonneg.mpr hr
      positivity
    simp only [D, charges, Q, ite_true, Real.sq_sqrt hp]
    rw [show 1 + 4 * u ^ n * (u ^ n - 1) = (2 * u ^ n - 1) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
    ring
  have ho (i : ι) (hi : i ≠ i₀) : D.X i = 1 := by norm_num [D, charges, Q, hi]
  have hw (i : ι) : D.p i = (n : ℝ)⁻¹ := rfl
  refine ⟨Q, ?_, ?_, ?_⟩
  · change D.A = u
    unfold Data.A
    rw [prod_eq_single_of_mem i₀ (mem_univ _) (fun i _ hi => by rw [ho i hi, Real.one_rpow]),
      hX, hw, Real.pow_rpow_inv_natCast hu'.le (by omega)]
  · have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hn
    obtain ⟨j, hj⟩ := exists_ne i₀
    change D.B = 0
    unfold Data.B
    apply prod_eq_zero (mem_univ j)
    rw [ho j hj, sub_self, Real.zero_rpow (D.hp j).ne']
  · have he : 1 - D.g = (n : ℝ)⁻¹ * cost (u ^ n) := by
      unfold Data.g
      conv => lhs; lhs; rw [← D.total]
      rw [← sum_sub_distrib, sum_eq_single_of_mem i₀ (mem_univ _) (fun i _ hi => by
        rw [ho i hi]; ring_nf)]
      rw [hX, hw]
      unfold cost
      ring
    have hk : u⁻¹ ^ n ≤ 1 := by rw [inv_pow]; exact inv_le_one_of_one_le₀ hr
    have hc : cost (u ^ n) = 2 * (1 - u⁻¹ ^ n) / (2 - u⁻¹ ^ n) := by
      have hp : 0 < 2 * u ^ n - 1 := by linarith
      unfold cost
      rw [inv_pow]
      field_simp
      ring
    rw [hc] at he
    change 1 / D.g = 1 + excess n (u⁻¹ ^ n)
    rw [fraction hn hk, div_eq_div_iff D.g_bounds.1.ne' (hn0.trans_le (denom_ge hn hk)).ne']
    have hd : 0 < 2 - u⁻¹ ^ n := by linarith
    rw [← div_eq_inv_mul, eq_div_iff hn0.ne', eq_div_iff hd.ne'] at he
    unfold denom
    linarith


def amplitude (z c : ℝ) := √(2 * c ^ 2 / ((1 + c) * z ^ 2))
def profile (n : ℕ) (z c : ℝ) :=
  (c + c ^ 2 * (1 + excess n ((amplitude z c)⁻¹ ^ n)) + 2 * (1 - c ^ 2)) / (2 * c / z)

theorem path_start (hz : 0 < z) (hz' : z ≤ 1) :
    0 < z / k z ∧ z / k z ≤ 1 ∧ 2 * (z / k z) ^ 2 = (1 + z / k z) * z ^ 2 := by
  obtain ⟨hk, he⟩ := k_props hz.le hz'
  have hk' : 0 < k z := by linarith
  refine ⟨by positivity, (div_le_one hk').mpr (hz'.trans hk), ?_⟩
  field_simp
  linarith

theorem amp_ge (hz : 0 < z) (hz' : z ≤ 1) (h : z / k z ≤ c) :
    1 ≤ amplitude z c := by
  obtain ⟨hp, _, he⟩ := path_start hz hz'
  have hc := hp.trans_le h
  have hm : 2 * (z / k z) ^ 2 * (1 + c) ≤ 2 * c ^ 2 * (1 + z / k z) := by
    nlinarith [mul_nonneg (mul_nonneg hp.le hc.le) (sub_nonneg.mpr h)]
  unfold amplitude
  rw [Real.le_sqrt (by norm_num) (by positivity), one_pow, one_le_div (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < 1 + z / k z by positivity)
  linarith only [hm, congrArg (fun x => x * (1 + c)) he]

theorem endpoints (n : ℕ) (hz : 0 < z) (hz' : z ≤ 1) :
    profile n z 1 = lower n z ∧ profile n z (z / k z) = cap z := by
  have ha : amplitude z 1 = z⁻¹ := by
    unfold amplitude
    rw [show 2 * (1:ℝ) ^ 2 / ((1 + 1) * z ^ 2) = (z⁻¹) ^ 2 by field_simp; ring,
      Real.sqrt_sq (by positivity)]
  obtain ⟨hp, _, he⟩ := path_start hz hz'
  have hb : amplitude z (z / k z) = 1 := by
    unfold amplitude
    rw [he, div_self (by positivity), Real.sqrt_one]
  constructor
  · unfold profile lower
    rw [ha, inv_inv]
    field_simp
    ring
  · have hk := (k_props hz.le hz').1
    have hk' : 0 < k z := by linarith
    unfold profile cap
    rw [hb, inv_one, one_pow, show excess n 1 = 0 by simp [excess]]
    field_simp
    linarith [(k_props hz.le hz').2]

theorem profile_continuous (hn : 2 ≤ n) (hz : 0 < z) (hz' : z ≤ 1) :
    ContinuousOn (profile n z) (Set.Icc (z / k z) 1) := by
  intro c h
  have hc := (path_start hz hz').1.trans_le h.1
  have hu := amp_ge hz hz' h.1
  have hu' : 0 < amplitude z c := by linarith
  have hd : 0 < denom n ((amplitude z c)⁻¹ ^ n) :=
    lt_of_lt_of_le (by exact_mod_cast (show 0 < n by omega))
      (denom_ge hn (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hu)))
  apply ContinuousAt.continuousWithinAt
  unfold profile excess denom amplitude
  unfold denom amplitude at hd
  unfold amplitude at hu'
  fun_prop (disch := first | positivity | exact hd.ne' | exact hu'.ne')

theorem path_point [Nonempty ι] (hn : 2 ≤ Fintype.card ι) (i₀ : ι)
    (hz : 0 < z) (hz' : z ≤ 1) (h : c ∈ Set.Icc (z / k z) 1) :
    ∃ Q : ι → ℝ, (charges Q).zeta c = z ∧
      (charges Q).response c = profile (Fintype.card ι) z c := by
  have hc := (path_start hz hz').1.trans_le h.1
  have hu := amp_ge hz hz' h.1
  have hu' : 0 < amplitude z c := by linarith
  obtain ⟨Q, ha, hb, hg⟩ := single hn i₀ hu
  have hf : √((charges Q).F c) = 2 * c / z := by
    rw [Real.sqrt_eq_iff_eq_sq ((charges Q).Fpos hc.le h.2).le (by positivity)]
    unfold Data.F
    rw [ha, hb]
    unfold amplitude
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    ring
  refine ⟨Q, ?_, ?_⟩
  · unfold Data.zeta
    rw [hf]
    field_simp
  · unfold Data.response profile
    rw [hf, ha, hb, ← hg]
    rw [show (amplitude z c ^ 2 + 0 ^ 2) / (amplitude z c ^ 2 - 0 ^ 2) = 1 by
      simp [hu'.ne']]
    ring

def Attains (ι : Type*) [Fintype ι] [Nonempty ι] (z y : ℝ) : Prop :=
  ∃ (Q : ι → ℝ) (J : ℝ), J ^ 2 < (charges Q).H 1 ^ 2 ∧
    (charges Q).Z J = z ∧ (charges Q).Y J = y

/-- Entire positive-temperature region, using the mass and entropy derivatives. -/
theorem region (ι : Type*) [Fintype ι] [Nonempty ι] (hn : 2 ≤ Fintype.card ι) (z y : ℝ) :
    Attains ι z y ↔ 0 < z ∧ z ≤ 1 ∧ lower (Fintype.card ι) z ≤ y ∧ y ≤ cap z := by
  constructor
  · rintro ⟨Q, J, hj, rfl, rfl⟩
    let D := charges Q
    have hh := D.H_pos
    let c := √(1 - J ^ 2 / D.H 1 ^ 2)
    have hp : 0 < 1 - J ^ 2 / D.H 1 ^ 2 :=
      sub_pos.mpr ((div_lt_one (by positivity)).mpr hj)
    have hc : 0 < c := Real.sqrt_pos.mpr hp
    have he : c ^ 2 = 1 - J ^ 2 / D.H 1 ^ 2 := Real.sq_sqrt hp.le
    have hc' : c ≤ 1 := by nlinarith [div_nonneg (sq_nonneg J) (sq_nonneg (D.H 1))]
    have hJ : J ^ 2 = (1 - c ^ 2) * D.H 1 ^ 2 := by
      rw [he]
      field_simp
      ring
    obtain ⟨_, _, hz, hy, _⟩ := D.reduction hc hc' hJ
    change 0 < D.Z J ∧ D.Z J ≤ 1 ∧ lower _ (D.Z J) ≤ D.Y J ∧ D.Y J ≤ cap (D.Z J)
    rw [hz, hy]
    have h := D.main hc.le hc'
    exact ⟨div_pos (by positivity) (Real.sqrt_pos.mpr (D.Fpos hc.le hc')), h.2.1,
      D.lower_bound hn (fun _ => rfl) hc.le hc', h.2.2.2.1⟩
  · rintro ⟨hz, hz', hl, hu⟩
    obtain ⟨h1, h2⟩ := endpoints (Fintype.card ι) hz hz'
    rw [← h1] at hl
    rw [← h2] at hu
    obtain ⟨c, hc, e⟩ := intermediate_value_Icc' (path_start hz hz').2.1
      (profile_continuous hn hz hz') (show y ∈ Set.Icc _ _ from ⟨hl, hu⟩)
    have hc0 := (path_start hz hz').1.trans_le hc.1
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨Q, he, hf⟩ := path_point hn i₀ hz hz' hc
    let D := charges Q
    have hh := D.H_pos
    let J := √((1 - c ^ 2) * D.H 1 ^ 2)
    have hJ : J ^ 2 = (1 - c ^ 2) * D.H 1 ^ 2 :=
      Real.sq_sqrt (mul_nonneg (by nlinarith [hc.2]) (sq_nonneg _))
    obtain ⟨_, _, ht, hw, _⟩ := D.reduction hc0 hc.2 hJ
    refine ⟨Q, J, ?_, ht.trans he, hw.trans (hf.trans e)⟩
    change J ^ 2 < D.H 1 ^ 2
    linarith [mul_pos (pow_pos hc0 2) (pow_pos hh 2)]

end ManyChargeHeat
