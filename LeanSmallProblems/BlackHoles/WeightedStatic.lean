module
public import LeanSmallProblems.BlackHoles.ChargeStatic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The sharp static interval for arbitrary real weights is determined by the
smallest weight. This also covers the single-field case. -/

@[expose] public section
noncomputable section
namespace ManyChargeHeat
namespace Weighted
open Finset
variable {ι : Type*} [Fintype ι] {x a u : ℝ}

def floorY (a z : ℝ) := (1 + 1 / (1 - a * cost ((z⁻¹) ^ a⁻¹))) / (2 * z⁻¹)

private theorem cost_inv (hx : 1 ≤ x) :
    cost x = 2 * (1 - x⁻¹) / (2 - x⁻¹) := by
  have h1 : 0 < x := by linarith
  have h2 : 0 < 2*x - 1 := by linarith
  unfold cost
  field_simp
  ring

theorem cost_rpow (hx : 1 ≤ x) (ha : 1 ≤ a) : cost (x ^ a) ≤ a * cost x := by
  have hx' : 0 < x := by linarith
  have ha' : 0 < a := by linarith
  have hle : x ≤ x ^ a := by simpa using Real.rpow_le_rpow_of_exponent_le hx ha
  have hi := inv_le_one_of_one_le₀ hx
  have hj := inv_anti₀ hx' hle
  have hb := one_add_mul_self_le_rpow_one_add (s := x⁻¹ - 1) (by
    linarith [inv_pos.mpr hx']) ha
  rw [show 1 + (x⁻¹ - 1) = x⁻¹ by ring, Real.inv_rpow hx'.le] at hb
  rw [cost_inv (hx.trans hle), cost_inv hx, ← mul_div_assoc]
  exact div_le_div₀ (by linarith) (by linarith)
    (by linarith) (by linarith)

theorem concentration (D : Data ι) (ha : 0 < a) (hm : ∀ i, a ≤ D.p i) :
    a * cost (D.A ^ a⁻¹) ≤ 1 - D.g := by
  classical
  have he (s : Finset ι) : (∏ i ∈ s, D.X i ^ D.p i) ^ a⁻¹ =
      ∏ i ∈ s, D.X i ^ (D.p i / a) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi, prod_insert hi, Real.mul_rpow
        (Real.rpow_nonneg (D.pos i).le _)
        (prod_nonneg fun j _ => Real.rpow_nonneg (D.pos j).le _), ih,
        ← Real.rpow_mul (D.pos i).le, div_eq_mul_inv]
  rw [Data.A, he]
  have H := cost_prod (fun i => D.X i ^ (D.p i / a))
    (fun i => Real.one_le_rpow (D.one i) (div_pos (D.hp i) ha).le) univ
  refine (mul_le_mul_of_nonneg_left H ha.le).trans ?_
  conv => rhs; rw [← D.total, Data.g]
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_left (cost_rpow (D.one i) ((one_le_div ha).mpr (hm i)))
    ha.le).trans_eq ?_
  unfold cost
  field_simp

theorem lower_bound (D : Data ι) (ha : 0 < a) (hm : ∀ i, a ≤ D.p i) :
    floorY a (D.Z 0) ≤ D.Y 0 := by
  rw [D.static_values.1, D.static_values.2.1, floorY, inv_inv]
  have hh := concentration D ha hm
  have := D.Apos
  exact div_le_div_of_nonneg_right (add_le_add le_rfl
    (one_div_le_one_div_of_le D.g_bounds.1 (by linarith))) (by positivity)

/-- At fixed temperature we can continuously move charge from a chosen slot
to the equal configuration while keeping all weights fixed. -/
theorem path {p : ι → ℝ} (hp : ∀ i, 0 < p i) (htot : ∑ i, p i = 1)
    (i₀ : ι) (hu : 1 ≤ u) :
    ∃ f : ℝ → Data ι, (∀ t ∈ Set.Icc 1 u, (f t).p = p ∧ (f t).A = u) ∧
      ContinuousOn (fun t => (f t).Y 0) (Set.Icc 1 u) ∧
      (f 1).Y 0 = floorY (p i₀) u⁻¹ ∧ (f u).Y 0 = 1 := by
  classical
  let X : ℝ → ι → ℝ := fun t i => t * (if i = i₀ then (u / t) ^ (p i₀)⁻¹ else 1)
  let f := fun t => (⟨p, fun i => max 1 (X t i), hp, htot, fun _ => le_max_left _ _⟩ : Data ι)
  have hu' : 0 < u := by linarith
  have ha := hp i₀
  have he (t : ℝ) (ht : t ∈ Set.Icc 1 u) (i : ι) : (f t).X i = X t i := by
    apply max_eq_right
    have ht' : 0 < t := by linarith [ht.1]
    unfold X
    split
    · exact one_le_mul_of_one_le_of_one_le ht.1
        (Real.one_le_rpow ((one_le_div ht').mpr ht.2) (by positivity))
    · simpa using ht.1
  have hA (t : ℝ) (ht : t ∈ Set.Icc 1 u) : (f t).A = u := by
    have ht' : 0 < t := by linarith [ht.1]
    have hid (i : ι) : (f t).X i ^ (f t).p i =
        t ^ p i * (if i = i₀ then u / t else 1) := by
      rw [he t ht]
      change X t i ^ p i = _
      unfold X
      split
      · subst i
        rw [Real.mul_rpow ht'.le (by positivity), ← Real.rpow_mul (by positivity),
          inv_mul_cancel₀ ha.ne', Real.rpow_one]
      · simp
    unfold Data.A
    simp_rw [hid]
    rw [prod_mul_distrib, ← Real.rpow_sum_of_pos ht', htot, Real.rpow_one, prod_ite_eq',
      ite_eq_left (mem_univ _)]
    field_simp
  refine ⟨f, fun t ht => ⟨rfl, hA t ht⟩, ?_, ?_, ?_⟩
  · have hg : ContinuousOn (fun t => (f t).g) (Set.Icc 1 u) := by
      apply continuousOn_finsetSum
      intro i _ t ht
      have ht' : 0 < t := by linarith [ht.1]
      have h1 : 0 < 2 * (f t).X i - 1 := by linarith [(f t).one i]
      have hX : ContinuousAt (fun s => X s i) t := by
        unfold X
        split <;> fun_prop (disch := positivity)
      have hY : ContinuousAt (fun s => (f s).X i) t := continuousAt_const.max hX
      apply ContinuousAt.continuousWithinAt
      change ContinuousAt (fun s => p i * (2 * (f s).X i - 1)⁻¹) t
      fun_prop (disch := exact h1.ne')
    refine ContinuousOn.congr (f := fun t => (1 + 1 / (f t).g) / (2 * u)) ?_ ?_
    · fun_prop (disch := intro t _; exact (f t).g_bounds.1.ne')
    · intro t ht
      simp only [(f t).static_values.2.1, hA t ht]
  · have h1 : (1:ℝ) ∈ Set.Icc 1 u := ⟨le_rfl, hu⟩
    have hg : 1 - (f 1).g = p i₀ * cost (u ^ (p i₀)⁻¹) := by
      unfold Data.g
      conv => lhs; lhs; rw [← (f 1).total]
      rw [← sum_sub_distrib, sum_eq_single_of_mem i₀ (mem_univ _) (fun i _ hi => by
        rw [he 1 h1]; norm_num [X, hi])]
      rw [he 1 h1]
      simp [X, cost, show (f 1).p i₀ = p i₀ from rfl]
      ring
    rw [(f 1).static_values.2.1, hA 1 h1, floorY, inv_inv, ← hg, sub_sub_cancel]
  · rw [(f u).static_values.2.2]
    intro i j
    simp [he u ⟨hu, le_rfl⟩, X, div_self hu'.ne']

theorem region {p : ι → ℝ} (hp : ∀ i, 0 < p i) (htot : ∑ i, p i = 1)
    (i₀ : ι) (hm : ∀ i, p i₀ ≤ p i) (z y : ℝ) :
    (∃ D : Data ι, D.p = p ∧ D.Z 0 = z ∧ D.Y 0 = y) ↔
    0 < z ∧ z ≤ 1 ∧ floorY (p i₀) z ≤ y ∧ y ≤ 1 := by
  constructor
  · rintro ⟨D, rfl, rfl, rfl⟩
    refine ⟨?_, ?_, lower_bound D (hp i₀) hm, D.static_le⟩
    · rw [D.static_values.1]; exact inv_pos.mpr D.Apos
    · rw [D.static_values.1]; exact inv_le_one_of_one_le₀ (by linarith [D.sep, D.Bnonneg])
  · rintro ⟨hz, hz', hl, hu⟩
    have h := (one_le_inv₀ hz).mpr hz'
    obtain ⟨f, hw, hc, h1, h2⟩ := path hp htot i₀ h
    rw [inv_inv] at h1
    rw [← h1] at hl
    have hy : y ≤ (f z⁻¹).Y 0 := h2.symm ▸ hu
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc h hc
      (show y ∈ Set.Icc _ _ from ⟨hl, hy⟩)
    refine ⟨f t, (hw t ht).1, ?_, he⟩
    rw [(f t).static_values.1, (hw t ht).2, inv_inv]

end Weighted
end ManyChargeHeat
