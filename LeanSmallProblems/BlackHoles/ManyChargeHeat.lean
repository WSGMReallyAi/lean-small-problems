module
public import LeanSmallProblems.BlackHoles.RotatingHeat
public import Mathlib.Analysis.MeanInequalities

/-!
# Thermodynamic bounds for arbitrarily many charge factors

Equal weights give the static U(1)^n family of hep-th/9610170 §6 and, for
n = 4, the rotating STU expressions of arXiv:1806.11134 §3.4 (nonnegative boosts).
Other rotating weights describe a mathematical model. See notes/many-charge-heat.md.
-/

@[expose] public section
noncomputable section
namespace ManyChargeHeat
open RotatingHeat Finset

variable {ι : Type*} [Fintype ι]

/-- X i = (1 + √(1 + (charge i / m)²))/2. Zero weights can be omitted. -/
structure Data (ι : Type*) [Fintype ι] where
  p : ι → ℝ
  X : ι → ℝ
  hp : ∀ i, 0 < p i
  total : ∑ i, p i = 1
  one : ∀ i, 1 ≤ X i

namespace Data
variable (D : Data ι)

def A := ∏ i, D.X i ^ D.p i
def B := ∏ i, (D.X i - 1) ^ D.p i
def g := ∑ i, D.p i * (2 * D.X i - 1)⁻¹

theorem pos (i : ι) : 0 < D.X i := by linarith [D.one i]

theorem Apos : 0 < D.A := prod_pos fun i _ => Real.rpow_pos_of_pos (D.pos i) _
theorem Bnonneg : 0 ≤ D.B :=
  prod_nonneg fun i _ => Real.rpow_nonneg (sub_nonneg.mpr (D.one i)) _

theorem am : 1 / D.A ≤ ∑ i, D.p i * (D.X i)⁻¹ := by
  have H := Real.geom_mean_le_arith_mean_weighted univ D.p (fun i => (D.X i)⁻¹)
    (fun i _ => (D.hp i).le) D.total (fun i _ => (inv_pos.mpr (D.pos i)).le)
  simpa only [Real.inv_rpow (D.pos _).le, prod_inv_distrib, one_div, A] using H

theorem sep : 1 ≤ D.A - D.B := by
  have H := Real.geom_mean_le_arith_mean_weighted univ D.p
    (fun i => (D.X i - 1) / D.X i) (fun i _ => (D.hp i).le) D.total
    (fun i _ => div_nonneg (sub_nonneg.mpr (D.one i)) (D.pos i).le)
  have he : D.B / D.A ≤ ∑ i, D.p i * ((D.X i - 1) / D.X i) := by
    simpa only [Real.div_rpow (sub_nonneg.mpr (D.one _)) (D.pos _).le,
      prod_div_distrib, A, B] using H
  have hh : 1 / D.A + D.B / D.A ≤ 1 := by
    refine (add_le_add D.am he).trans ?_
    rw [← sum_add_distrib]
    refine le_trans ?_ D.total.le
    apply le_of_eq
    refine sum_congr rfl fun i _ => ?_
    have := D.pos i
    field_simp
    ring
  rw [← add_div, div_le_one D.Apos] at hh
  linarith

theorem g_bounds : 0 < D.g ∧ D.g ≤ 1 := by
  have hn : (univ : Finset ι).Nonempty := by
    by_contra! h
    have := D.total
    rw [h, sum_empty] at this
    norm_num at this
  constructor
  · exact sum_pos (fun i _ => mul_pos (D.hp i)
      (inv_pos.mpr (by linarith [D.one i]))) hn
  · refine le_trans ?_ D.total.le
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (D.hp i).le
      (inv_le_one_of_one_le₀ (by linarith [D.one i]))

private theorem tangent {x v : ℝ} (hx : 1 ≤ x) :
    x⁻¹ * (1 + v) ^ 2 ≤ 2 * v ^ 2 + 2 * (2 * x - 1)⁻¹ := by
  have hx' : 0 < x := by linarith
  have hx'' : 0 < 2 * x - 1 := by linarith
  rw [← sub_nonneg, show 2 * v ^ 2 + 2 * (2 * x - 1)⁻¹ - x⁻¹ * (1 + v) ^ 2 =
    ((2 * x - 1) * v - 1) ^ 2 / (x * (2 * x - 1)) by field_simp; ring]
  positivity

theorem response_bound : 1 / D.g ≤ 2 * D.A - 1 ∧
    (1 / D.g = 2 * D.A - 1 → ∀ i j, D.X i = D.X j) := by
  have ha := D.Apos
  have hg := D.g_bounds.1
  have ht : (∑ i, D.p i * (D.X i)⁻¹) * (1 + D.g) ^ 2 ≤
      2 * D.g ^ 2 + 2 * D.g := by
    calc
      _ ≤ ∑ i, D.p i * (2 * D.g ^ 2 + 2 * (2 * D.X i - 1)⁻¹) := by
        rw [sum_mul]
        refine sum_le_sum fun i _ => ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (tangent (v := D.g) (D.one i)) (D.hp i).le
      _ = (∑ i, D.p i) * (2 * D.g ^ 2) + 2 * D.g := by
        conv => rhs; rhs; rw [g]
        rw [sum_mul, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ = _ := by rw [D.total, one_mul]
  have hb : (∑ i, D.p i * (D.X i)⁻¹) * (1 + D.g) ≤ 2 * D.g := by
    apply le_of_mul_le_mul_right _ (show 0 < 1 + D.g by positivity)
    linarith
  have he := (mul_le_mul_of_nonneg_right D.am (by positivity : 0 ≤ 1 + D.g)).trans hb
  field_simp at he
  constructor
  · field_simp
    linarith
  · intro e i j
    field_simp at e
    have ha' : (∑ i, D.p i * (D.X i)⁻¹) ≤ 1 / D.A := by
      apply le_of_mul_le_mul_right _ (show 0 < 1 + D.g by positivity)
      refine hb.trans ?_
      field_simp
      linarith
    have hem := Real.geom_mean_eq_arith_mean_weighted_iff_of_pos univ D.p
      (fun i => (D.X i)⁻¹) (fun i _ => D.hp i) D.total (fun i _ => (inv_pos.mpr (D.pos i)).le)
    apply inv_injective
    apply hem.mp _ i (mem_univ _) j (mem_univ _)
    simpa only [Real.inv_rpow (D.pos _).le, prod_inv_distrib, one_div, A] using
      le_antisymm D.am ha'

end Data

variable {z Z a s Y y c v W : ℝ}

def den (z : ℝ) := k z ^ 2 * (k z + 1)

private theorem cap_formula (hz : 0 ≤ z) (hz' : z ≤ 1) :
    cap z = 3 * (k z)⁻¹ - 2 * ((k z)⁻¹) ^ 3 := by
  obtain ⟨hk, he⟩ := k_props hz hz'
  have hp : 0 < k z := by linarith
  unfold cap
  field_simp
  linear_combination -(2 + z * k z) * he

/-- Control both the Kerr envelope and the coefficient as temperature decreases. -/
theorem compare_k (ha : 0 ≤ a) (ha' : a ≤ 1) (hZ : 0 ≤ Z) (hZ' : Z ≤ 1) :
    cap Z ≤ cap (a * Z) ∧ a * den (a * Z) ≤ den Z := by
  have hz : 0 ≤ a * Z := by positivity
  have hz' : a * Z ≤ 1 := (mul_le_of_le_one_left hZ ha').trans hZ'
  obtain ⟨hk, ek⟩ := k_props hz hz'
  obtain ⟨hh, eh⟩ := k_props hZ hZ'
  have hk' : 0 < k (a * Z) := by linarith
  have hh' : 0 < k Z := by linarith
  have he : (k (a * Z) - k Z) * (k (a * Z) + k Z + a * Z) = (1 - a) * Z * k Z := by
    linear_combination ek - eh
  have hle : k Z ≤ k (a * Z) := by
    have := sub_nonneg.mpr ha'
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (he.symm ▸
      (by positivity : 0 ≤ (1 - a) * Z * k Z)) (by positivity))
  constructor
  · rw [cap_formula hz hz', cap_formula hZ hZ']
    have hu := (inv_le_inv₀ hk' hh').mpr hle
    have hi : 1 ≤ 2 * (k (a * Z))⁻¹ ^ 2 := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      nlinarith
    have hi' : 0 ≤ 2 * ((k Z)⁻¹ ^ 2 + (k Z)⁻¹ * (k (a * Z))⁻¹ +
        (k (a * Z))⁻¹ ^ 2) - 3 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (inv_pos.mpr hk').le]
    linarith only [mul_nonneg (sub_nonneg.mpr hu) hi']
  · have h1 : 3 ≤ (k (a * Z) + k Z + a * Z) * k (a * Z) := by nlinarith
    have h2 : Z * k Z ≤ 1 := by nlinarith
    have h3 : 3 * (k (a * Z) - k Z) ≤ (1 - a) * k (a * Z) := by
      have hs := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hle)
      have ht := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (1 - a) * k (a * Z) by
        have := sub_nonneg.mpr ha'
        positivity)
      linarith only [hs, ht, congrArg (fun x => x * k (a * Z)) he]
    have h4 : k (a * Z) ^ 2 + k (a * Z) * k Z + k Z ^ 2 + k (a * Z) + k Z ≤
        3 * k (a * Z) * (k (a * Z) + 1) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hle) hh'.le]
    unfold den
    linarith only [mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr hle),
      mul_le_mul_of_nonneg_right h3 (show 0 ≤ k (a * Z) * (k (a * Z) + 1) by positivity)]

theorem transfer (ha : 0 ≤ a) (ha' : a ≤ 1) (hZ : 0 ≤ Z) (hZ' : Z ≤ 1)
    (hY : 1 ≤ Y) (hu : Y ≤ cap Z) (hs : 0 ≤ s)
    (hc : den Z * (Y - 1) ≤ (2 + Z) * s)
    (hy : y ≤ a * Y + (1 - a) * (1 - s)) :
    y ≤ cap (a * Z) ∧ den (a * Z) * (y - 1) ≤ (2 + a * Z) * s := by
  obtain ⟨hle, hd⟩ := compare_k ha ha' hZ hZ'
  have hm := sub_nonneg.mpr ha'
  have hk := (k_props (mul_nonneg ha hZ) ((mul_le_of_le_one_left hZ ha').trans hZ')).1
  have hp : 1 ≤ den (a * Z) := by
    unfold den
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hk 3]
  constructor
  · refine le_trans ?_ (hu.trans hle)
    nlinarith [mul_nonneg hm hs, mul_nonneg hm (sub_nonneg.mpr hY)]
  · linarith only [mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ den (a * Z)),
      mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hY), hc,
      mul_le_mul_of_nonneg_right (hZ'.trans hp) (mul_nonneg hm hs)]

def temp0 (c W : ℝ) := 2 * c / W
def heat0 (c v W : ℝ) := (c + v + (1 - c ^ 2) / v) / W
def spin (c v W : ℝ) := 4 * (1 - c ^ 2) * v ^ 2 / W ^ 4

/-- Comparator at equal charges, with the same normalized squared spin. -/
theorem comparator (hc : 0 ≤ c) (hc' : c ≤ 1) (hv : 1 ≤ v)
    (hw : 0 < W) (e : W ^ 2 = v ^ 2 + 2 * c * v + 1) :
    State ((v ^ 2 - 1) / W ^ 2) (1 - 4 * c * v / W ^ 2) (2 * v / W)
      (temp0 c W) (heat0 c v W) ∧
    1 - 4 * c * v / W ^ 2 - ((v ^ 2 - 1) / W ^ 2) ^ 2 = spin c v W := by
  have hv' : 0 < v := by linarith
  refine ⟨⟨div_nonneg (by nlinarith) (by positivity), ?_, sub_le_self _ (by positivity),
    by positivity, ?_, ?_, ?_⟩, ?_⟩
  · rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith [sq_nonneg (v - 1)]
  · field_simp
    linarith
  · unfold temp0
    field_simp
    ring
  · unfold temp0 heat0
    field_simp
    linarith
  · unfold spin
    field_simp
    linear_combination (W ^ 2 + v ^ 2 - 2 * c * v + 1) * e

theorem room (hc : 0 ≤ c) (hc' : c ≤ 1) (hv : 1 ≤ v)
    (hw : 0 < W) (e : W ^ 2 = v ^ 2 + 2 * c * v + 1) :
    0 ≤ spin c v W ∧ c ^ 2 * (v + 1) / W ≤ 1 - spin c v W := by
  have hv' : 0 < v := by linarith
  have h1 : 0 ≤ 1 - c ^ 2 := by nlinarith
  have h2 : 2 * v * (1 + c) ≤ W ^ 2 := by nlinarith [sq_nonneg (v - 1)]
  have h3 : c * (v + 1) ≤ W := by
    nlinarith [mul_nonneg h1 (sq_nonneg v),
      mul_nonneg (show 0 ≤ c - c ^ 2 by nlinarith) hv'.le]
  refine ⟨by unfold spin; positivity, ?_⟩
  have hs : spin c v W ≤ 1 - c := by
    unfold spin
    rw [div_le_iff₀ (by positivity)]
    have ht : 4 * (1 + c) * v ^ 2 ≤ W ^ 4 := by
      nlinarith [pow_le_pow_left₀ (by positivity) h2 2,
        mul_nonneg (by positivity : 0 ≤ c + c ^ 2) (sq_nonneg v)]
    linarith only [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hc')]
  apply le_trans _ (show c ≤ 1 - spin c v W by linarith)
  rw [div_le_iff₀ hw]
  nlinarith

def heat (a c v W g : ℝ) :=
  a * (c + c ^ 2 / g + (1 - c ^ 2) * (v + 1 / v)) / W

theorem bound {g : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hv : 1 ≤ v) (hw : 0 < W) (e : W ^ 2 = v ^ 2 + 2 * c * v + 1)
    (hg : a * (1 / g) ≤ v + 1 - a) :
    heat a c v W g ≤ cap (a * temp0 c W) ∧
    den (a * temp0 c W) * (heat a c v W g - 1) ≤ (2 + a * temp0 c W) * spin c v W := by
  obtain ⟨H, he⟩ := comparator hc hc' hv hw e
  obtain ⟨hs, hr⟩ := room hc hc' hv hw e
  have hb := H.correction hs he.le
  have hY := H.sign.1.mpr (by linarith)
  apply transfer ha.le ha' H.domain.1 H.domain.2 hY H.upper.1 hs hb.1
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr ha')))
  unfold heat heat0
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hw]
  simp only [div_eq_mul_inv, one_mul] at hg ⊢
  linarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg c)]

namespace Data
variable (D : Data ι)

/-- With x = S/π and nonextremality parameter m, F = x/m². -/
def F (c : ℝ) := 2 * ((1 + c) * D.A ^ 2 + (1 - c) * D.B ^ 2)
def zeta (c : ℝ) := 2 * c / √(D.F c)
def response (c : ℝ) :=
  (c + c ^ 2 / D.g + 2 * (1 - c ^ 2) * ((D.A ^ 2 + D.B ^ 2) / (D.A ^ 2 - D.B ^ 2))) /
    √(D.F c)
def spinSq (c : ℝ) := 4 * (1 - c ^ 2) * (D.A ^ 2 - D.B ^ 2) ^ 2 / (D.F c) ^ 2

theorem gap : 0 < D.A ^ 2 - D.B ^ 2 := by nlinarith [D.sep, D.Bnonneg]

theorem Fpos (hc : 0 ≤ c) (hc' : c ≤ 1) : 0 < D.F c := by
  have := D.Apos
  have := sub_nonneg.mpr hc'
  unfold F
  positivity

theorem main (hc : 0 ≤ c) (hc' : c ≤ 1) :
    0 ≤ D.zeta c ∧ D.zeta c ≤ 1 ∧ D.zeta c ≤ D.response c ∧
    D.response c ≤ cap (D.zeta c) ∧
    den (D.zeta c) * (D.response c - 1) ≤ (2 + D.zeta c) * D.spinSq c := by
  let b := D.A - D.B
  let v := (D.A + D.B) / b
  let W := √(D.F c) / b
  have hb : 0 < b := by unfold b; linarith [D.sep]
  have hv : 1 ≤ v := (one_le_div hb).mpr (by unfold b; linarith [D.Bnonneg])
  have hf := D.Fpos hc hc'
  have hp := Real.sqrt_pos.mpr hf
  have hw : 0 < W := div_pos hp hb
  have he : W ^ 2 = v ^ 2 + 2 * c * v + 1 := by
    unfold W v
    rw [div_pow, Real.sq_sqrt hf.le]
    field_simp
    unfold b F
    ring
  have ha : 1 / b ≤ 1 := (div_le_one hb).mpr D.sep
  have hg : 1 / b * (1 / D.g) ≤ v + 1 - 1 / b := by
    unfold v
    rw [div_mul_eq_mul_div, one_mul, ← sub_add_eq_add_sub]
    field_simp
    unfold b
    linarith [D.response_bound.1]
  have ht : D.zeta c = 1 / b * temp0 c W := by
    unfold zeta temp0 W
    field_simp
  have hs : D.spinSq c = spin c v W := by
    unfold spinSq spin v W
    rw [show (√(D.F c) / b) ^ 4 = (D.F c / b ^ 2) ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, div_pow, Real.sq_sqrt hf.le]]
    field_simp
    unfold b
    ring
  have hy : D.response c = heat (1 / b) c v W D.g := by
    have hq : 2 * ((D.A ^ 2 + D.B ^ 2) / (D.A ^ 2 - D.B ^ 2)) = v + 1 / v := by
      have := D.gap
      have hsum : 0 < D.A + D.B := by linarith [D.Apos, D.Bnonneg]
      unfold v
      field_simp
      unfold b
      ring
    unfold response heat W
    rw [show 2 * (1 - c ^ 2) * ((D.A ^ 2 + D.B ^ 2) / (D.A ^ 2 - D.B ^ 2)) =
      (1 - c ^ 2) * (v + 1 / v) by rw [← hq]; ring]
    field_simp
  have hl : D.zeta c ≤ D.response c := by
    have hr : 1 ≤ (D.A ^ 2 + D.B ^ 2) / (D.A ^ 2 - D.B ^ 2) :=
      (one_le_div D.gap).mpr (by nlinarith)
    have h1 : c ^ 2 ≤ c ^ 2 / D.g :=
      le_div_self (sq_nonneg c) D.g_bounds.1 D.g_bounds.2
    unfold zeta response
    rw [div_le_div_iff_of_pos_right hp]
    nlinarith [mul_nonneg (show 0 ≤ 1 - c ^ 2 by nlinarith) (sub_nonneg.mpr hr)]
  obtain ⟨hZ, hZ'⟩ := (comparator hc hc' hv hw he).1.domain
  refine ⟨by unfold zeta; positivity, ht.le.trans ((mul_le_of_le_one_left hZ ha).trans hZ'),
    hl, ?_⟩
  rw [ht, hy, hs]
  exact bound (by positivity) ha hc hc' hv hw he hg

theorem static :
    D.response 1 ≤ 1 ∧ (D.response 1 = 1 ↔ ∀ i j, D.X i = D.X j) := by
  have ha := D.Apos
  have h : D.response 1 = (1 + 1 / D.g) / (2 * D.A) := by
    have he : D.F 1 = (2 * D.A) ^ 2 := by unfold F; ring
    simp [response, he, Real.sqrt_sq (by positivity : 0 ≤ 2 * D.A)]
  rw [h, div_le_one (by positivity), div_eq_iff (by positivity)]
  refine ⟨by linarith [D.response_bound.1], fun e => D.response_bound.2 (by linarith), ?_⟩
  intro e
  have hn : (univ : Finset ι).Nonempty := by
    by_contra! hem
    have := D.total
    rw [hem, sum_empty] at this
    norm_num at this
  obtain ⟨j, _⟩ := hn
  have hA : D.A = D.X j := by
    unfold A
    simp_rw [fun i => e i j]
    rw [← Real.rpow_sum_of_pos (D.pos j), D.total, Real.rpow_one]
  have hg : D.g = (2 * D.X j - 1)⁻¹ := by
    unfold g
    simp_rw [fun i => e i j]
    rw [← sum_mul, D.total, one_mul]
  rw [hA, hg, one_div, inv_inv]
  ring

end Data

end ManyChargeHeat
