module
public import LeanSmallProblems.BlackHoles.RotationFloorTreeScale

/-! # A two-sided certificate for the gap exponent
See notes/rotation-tree.md for the continuous comparison.
-/
@[expose] public section
noncomputable section
namespace RotationFloorTreeBand
open RotationFloorTreeScale Real

theorem lowerWeights :
    (816 / 1000 : ℝ) ^ 205 < 9 / 10 * a ^ 3 ∧
    (184 / 1000 : ℝ) ^ 205 < 1 / 4 * a ^ 25 := by
  norm_num [a]

theorem upperWeights :
    1.005 * a ^ 3 < (8163 / 10000 : ℝ) ^ 204 ∧
    0.52 * a ^ 25 < (1836 / 10000 : ℝ) ^ 204 := by
  norm_num [a]

/-- After the first split the squared drop at the left transition is at most a ^ 11. -/
theorem entrances :
    a ^ 2 + 2 * a ^ 4 + (2 * a ^ 6 + a * (2 * a ^ 2) ^ 2) / 2 ≤ 1.001 * a ^ 2 ∧
    a ^ 4 + 2 * a ^ 5 + (a * (2 * a ^ 2) ^ 2) / 2 ≤ 1.001 * a ^ 4 ∧
    a ^ 12 + 2 * a ^ 11 + a ^ 2 * (1.001 * a ^ 4) ^ 2 / 2 ≤ 0.502 * a ^ 10 := by
  norm_num [a]

/-- The lower estimate uses the subsequent M platform. -/
theorem leftEntry {Y Q Z err : ℝ} (pq : 0 ≤ Q)
    (lift : 0.99 * a ^ 10 ≤ Z) (tiny : err ≤ 0.01 * a ^ 10)
    (cross : 1 + Z - err ≤ Q ^ 2) (travel : Q ≤ Y + 1) :
    0.4 * a ^ 10 ≤ Y := by
  have h : (1 + 0.4 * a ^ 10) ^ 2 ≤ Q ^ 2 := by
    have c : (1 + 0.4 * a ^ 10) ^ 2 ≤ 1 + 0.99 * a ^ 10 - 0.01 * a ^ 10 := by norm_num [a]
    linarith
  have q := le_of_sq_le_sq h pq
  linarith

theorem speedRatio {u v t : ℝ}
    (hc : Real.cos (u + t) - Real.cos (v + t) ≠ 0)
    (hs : Real.sin (u + t) + Real.sin (v + t) ≠ 0) :
    (Real.cos u - Real.cos v) / (Real.cos (u + t) - Real.cos (v + t)) =
    (Real.sin u + Real.sin v) / (Real.sin (u + t) + Real.sin (v + t)) := by
  rw [div_eq_div_iff hc hs, Real.cos_add, Real.cos_add, Real.sin_add, Real.sin_add]
  linear_combination Real.sin t * Real.sin_sq_add_cos_sq u -
    Real.sin t * Real.sin_sq_add_cos_sq v

theorem rates :
    0.95 * a ^ 3 ≤ a * (0.99 * a ^ 2) * 0.99 * 0.99 ∧
    a * (1.002 * a ^ 2) ≤ 1.005 * a ^ 3 ∧
    0.30 * a ^ 25 ≤ a ^ 9 * (0.99 * a ^ 2) * (0.39 * a ^ 10) * (0.99 * a ^ 4) * 0.99 ^ 3 ∧
    a ^ 9 * (1.002 * a ^ 2) * (0.51 * a ^ 10) * (1.002 * a ^ 4) ≤ 0.52 * a ^ 25 := by
  norm_num [a]

theorem strictMargin :
    1.05 * (816 / 1000 : ℝ) ^ 205 ≤ 0.95 * a ^ 3 ∧
    1.05 * (184 / 1000 : ℝ) ^ 205 ≤ 0.30 * a ^ 25 := by
  constructor <;> linarith [lowerWeights.1, lowerWeights.2, show 0 < a ^ 3 by norm_num [a],
    show 0 < a ^ 25 by norm_num [a]]

open Finset

theorem wordTotal (v : Bool → ℝ) (n : ℕ) :
    ∑ w : Fin n → Bool, ∏ i, v (w i) = (v true + v false) ^ n := by
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool) (fun _ b => v b)]
  simp only [Fintype.sum_bool, prod_const, card_univ, Fintype.card_fin]

/-- Stopping probabilities and a lower bound for the distinct gaps. -/
theorem packing {α : Type*} (s : Finset α) (f : α → ℕ) (hf : Set.InjOn f s)
    (v : α → ℝ) (t : ℝ) (total : ∑ x ∈ s, v x = 1)
    (stopped : ∀ x ∈ s, v x ≤ t) {g : ℕ → ℝ} (cover : ∀ x ∈ s, t ^ 205 ≤ g (f x)) :
    ∃ u : Finset ℕ, 1 ≤ u.card * t ∧ ∀ i ∈ u, t ^ 205 ≤ g i := by
  classical
  refine ⟨s.image f, ?_, ?_⟩
  · rw [card_image_of_injOn hf]
    calc
      1 = ∑ x ∈ s, v x := total.symm
      _ ≤ ∑ _ ∈ s, t := sum_le_sum stopped
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  · intro i hi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    exact cover x hx

open Filter Topology

/-- Critical divergence even if the sets realizing the lower counts overlap. -/
theorem lowerMoment {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i)
    (counts : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t < ε ∧
      ∃ u : Finset ℕ, 1 ≤ u.card * t ∧ ∀ i ∈ u, t ^ 205 ≤ g i)
    {p : ℝ} (hp : 0 < p) (up : p ≤ 1 / 205) :
    ¬ Summable (fun i => g i ^ p) := by
  intro sm
  let L := ∑' i, g i ^ p
  have near : L - 1/2 < L := by linarith
  obtain ⟨k, hk⟩ := (sm.hasSum.tendsto_sum_nat.eventually (lt_mem_nhds near)).exists
  obtain ⟨t, ht, small, u, many, pay⟩ :=
    counts (1 / (2 * (k + 1 : ℝ))) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at small
  have tiny : t ≤ 1 := by nlinarith [mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) k)]
  let s := u \ range k
  have size : u.card ≤ s.card + k := by
    have a := card_le_card (show u ⊆ s ∪ range k from fun i hi =>
      mem_union.mpr (or_iff_not_imp_right.mpr (fun e => mem_sdiff.mpr ⟨hi, e⟩)))
    simpa using a.trans (card_union_le s (range k))
  have mass : 1/2 ≤ ∑ i ∈ s, g i ^ p := by
    calc
      _ ≤ s.card * t := by
        have f := mul_le_mul_of_nonneg_right
          (show (u.card : ℝ) ≤ s.card + (k : ℝ) by exact_mod_cast size) ht.le
        nlinarith
      _ = ∑ _ ∈ s, t := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        refine sum_le_sum (fun i hi => ?_)
        refine le_trans ?_ (Real.rpow_le_rpow (by positivity)
          (pay i (mem_sdiff.mp hi).1) hp.le)
        rw [← Real.rpow_natCast_mul ht.le]
        conv_lhs => rw [← Real.rpow_one t]
        exact Real.rpow_le_rpow_of_exponent_ge ht tiny (by norm_num; linarith)
  have dis : Disjoint (range k) s :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁
  have bd := sm.sum_le_tsum (range k ∪ s) (fun i _ => Real.rpow_nonneg (hg i) p)
  rw [sum_union dis] at bd
  change L - 1/2 < ∑ i ∈ range k, g i ^ p at hk
  change (∑ i ∈ range k, g i ^ p) + (∑ i ∈ s, g i ^ p) ≤ L at bd
  linarith

/-- Sum over the levels and the blocks. A common constant covers the
initial node, both transition nodes and the one exceptional first turn. -/
theorem upperMoment {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i)
    (s d : ℕ → ℕ) {C r : ℝ} (pc : 0 ≤ C) (pr : 0 ≤ r) (hr : r < 1)
    (bound : ∀ t n k : ℕ,
      (∑ i ∈ range t with (s i, d i) = (n, k), g i ^ ((1 : ℝ) / 204)) ≤
        C * r ^ n * (0.8163 + 0.1836 : ℝ) ^ k) :
    Summable (fun i => g i ^ ((1 : ℝ) / 204)) := by
  let p := (1 : ℝ) / 204
  let f := fun i => (s i, d i)
  let H : ℕ × ℕ → ℝ := fun x => C * r ^ x.1 * (0.8163 + 0.1836 : ℝ) ^ x.2
  have pos : 0 ≤ H := fun i => by unfold H; positivity
  have sm : Summable H := by
    rw [summable_prod_of_nonneg pos]
    have b := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 0.8163 + 0.1836)
      (by norm_num)
    constructor
    · exact fun n => b.mul_left (C * r ^ n)
    · simp only [H, tsum_mul_left]
      exact ((summable_geometric_of_lt_one pr hr).mul_left C).mul_right _
  apply summable_of_sum_range_le (fun i => Real.rpow_nonneg (hg i) p) (c := ∑' z, H z)
  intro t
  have inside : ∀ i ∈ range t, f i ∈ (range t).image f := fun i hi => mem_image_of_mem f hi
  rw [← sum_fiberwise_of_maps_to inside (fun i => g i ^ p)]
  exact (sum_le_sum (fun z _ => bound t z.1 z.2)).trans
    (sm.sum_le_tsum _ (fun z _ => pos z))

end RotationFloorTreeBand
