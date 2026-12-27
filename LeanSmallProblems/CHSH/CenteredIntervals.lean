module
public import LeanSmallProblems.CHSH.CenteredScores

/-! # Complementary cuts and a sharp quadratic constraint at singleton intervals -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Centered

theorem diff_bound {a b x y t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : b * x ^ 2 + a * y ^ 2 ≤ a * b * t) :
    (x - y) ^ 2 ≤ (a + b) * t := by
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  linear_combination mul_le_mul_of_nonneg_left h (add_pos ha hb).le +
    sq_nonneg (b * x + a * y)

theorem half_pin {a b u c k : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hb : u ≤ b)
    (hk : 0 ≤ k) (hk' : k ≤ u) (hc : c ^ 2 ≤ a * k)
    (hd : (u - c) ^ 2 ≤ b * (u - k)) :
    (-c - (max 0 (u - a) - (u - c))) ^ 2 ≤
      (a + b) * (c - (max 0 (u - a) - (u - c))) := by
  have hl : b * c ^ 2 + a * (u - c) ^ 2 ≤ a * b * u := by
    linear_combination mul_le_mul_of_nonneg_left hc (hu.trans hb) +
      mul_le_mul_of_nonneg_left hd ha
  rcases ha.eq_or_lt with ha | ha
  · have hz : c = 0 := by rw [← ha, zero_mul] at hc; nlinarith only [hc]
    simp only [← ha, hz, sub_zero, max_eq_right hu]
    ring_nf
    exact le_rfl
  rcases hu.eq_or_lt with hu | hu
  · have hz : c = 0 := by
      rw [le_antisymm (hk'.trans hu.ge) hk, mul_zero] at hc
      nlinarith only [hc]
    rw [max_eq_left (by linarith)]
    simp [← hu, hz]
  by_cases hm : u ≤ a
  · have h := diff_bound ha (hu.trans_le hb) hl
    rw [max_eq_left (by linarith)]
    nlinarith only [h]
  rw [max_eq_right (by linarith)]
  have h2 : (a + b - u) * c ^ 2 + u * (a - c) ^ 2 ≤ u * (a + b - u) * a := by
    linear_combination hl
  have h := diff_bound hu (show 0 < a + b - u by linarith) h2
  nlinarith only [h]

theorem paired_pin {a b u c k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hu' : u ≤ a + b) (hk : 0 ≤ k) (hk' : k ≤ u) (hc : c ^ 2 ≤ a * k)
    (hd : (u - c) ^ 2 ≤ b * (u - k)) :
    let l := max 0 (u - b) - c
    let r := max 0 (u - a) - (u - c)
    (l - r) ^ 2 ≤ (a + b) * (-l - r) := by
  dsimp only
  by_cases hh : u ≤ b
  · rw [max_eq_left (sub_nonpos.mpr hh), zero_sub, neg_neg]
    exact half_pin ha hu hh hk hk' hc hd
  let v := a + b - u
  let z := b - (u - c)
  let t := b - 2 * (u - c) + (u - k)
  have hv : 0 ≤ v := sub_nonneg.mpr hu'
  have hv' : v ≤ a := by unfold v; linarith
  have ht : 0 ≤ t := Column.aux_slack hb (sub_nonneg.mpr hk') hd
  have ht' : t ≤ v := by
    unfold t v
    linarith only [Column.aux_slack ha hk hc]
  have hz : z ^ 2 ≤ b * t := by unfold z t; linear_combination hd
  have hz' : (v - z) ^ 2 ≤ a * (v - t) := by unfold z v t; linear_combination hc
  have h := half_pin hb hv hv' ht ht' hz hz'
  rw [max_eq_right (show 0 ≤ u - b by linarith)]
  by_cases h' : u ≤ a
  · rw [max_eq_left (sub_nonpos.mpr h')]
    rw [max_eq_right (show 0 ≤ v - b by unfold v; linarith)] at h
    unfold v z at h
    linear_combination h
  rw [max_eq_right (show 0 ≤ u - a by linarith)]
  rw [max_eq_left (show v - b ≤ 0 by unfold v; linarith)] at h
  unfold v z at h
  linear_combination h

namespace Column

variable {J I : Type*} [Fintype J] [DecidableEq J]

theorem Valid.cut {A : Column J} (ha : A.Valid) (U : Finset J) :
    A.score U = max 0 (A.u - ∑ j ∈ Uᶜ, A.w j) - ∑ j ∈ U, A.z j ∧
    A.score Uᶜ = max 0 (A.u - ∑ j ∈ U, A.w j) - (A.u - ∑ j ∈ U, A.z j) := by
  refine ⟨rfl, ?_⟩
  simp only [score, raw, compl_compl, eq_sub_of_add_eq' ((sum_add_sum_compl U A.z).trans ha.2.1)]

theorem Valid.width {A : Column J} (ha : A.Valid) (U : Finset J) :
    - A.score U - A.score Uᶜ =
      min (min A.u (A.mass - A.u)) (min (∑ j ∈ U, A.w j) (∑ j ∈ Uᶜ, A.w j)) := by
  have hs : (∑ j ∈ U, A.w j) + ∑ j ∈ Uᶜ, A.w j = A.mass := sum_add_sum_compl U _
  rw [(ha.cut U).1, (ha.cut U).2]
  grind

theorem Valid.width_nonneg {A : Column J} (ha : A.Valid) (U : Finset J) :
    0 ≤ - A.score U - A.score Uᶜ := by
  rw [ha.width U]
  exact le_min (le_min ha.nonneg (sub_nonneg.mpr ha.bound))
    (le_min (sum_nonneg fun i _ => ha.1 i) (sum_nonneg fun i _ => ha.1 i))

theorem Valid.pin {A : Column J} (ha : A.Valid) (U : Finset J) :
    (A.score U - A.score Uᶜ) ^ 2 ≤ A.mass * (- A.score U - A.score Uᶜ) := by
  obtain ⟨t, ht, he, hb⟩ := ha.2.2
  have h1 : (∑ j ∈ U, A.w j) + ∑ j ∈ Uᶜ, A.w j = A.mass := sum_add_sum_compl U _
  have h2 : (∑ j ∈ U, t j) + ∑ j ∈ Uᶜ, t j = A.u := (sum_add_sum_compl U _).trans he
  have h3 : (∑ j ∈ U, A.z j) + ∑ j ∈ Uᶜ, A.z j = A.u :=
    (sum_add_sum_compl U _).trans ha.2.1
  have cs (V : Finset J) := sum_sq_le_sum_mul_sum_of_sq_le_mul V
    (fun j _ => ha.1 j) (fun j _ => ht j) (fun j _ => hb j)
  rw [(ha.cut U).1, (ha.cut U).2, ← h1]
  refine paired_pin (sum_nonneg fun j _ => ha.1 j) (sum_nonneg fun j _ => ha.1 j)
    ha.nonneg (by rw [h1]; exact ha.bound) (sum_nonneg fun j _ => ht j) ?_ (cs U) ?_
  · exact h2 ▸ le_add_of_nonneg_right (sum_nonneg fun j _ => ht j)
  · rw [← eq_sub_of_add_eq' h3, ← eq_sub_of_add_eq' h2]
    exact cs _

end Column

variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I]

def profile (A : I → Column J) (U : Finset J) : ℝ := ∑ i, (A i).score U

theorem aggregate_pin {A : I → Column J} (h : ∀ i, (A i).Valid) (U : Finset J) :
    (profile A U - profile A Uᶜ) ^ 2 ≤
      (∑ i, (A i).mass) * (-profile A U - profile A Uᶜ) := by
  have e := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun i _ => (h i).nonneg.trans (h i).bound)
    (fun i _ => (h i).width_nonneg U) (fun i _ => (h i).pin U)
  simpa only [profile, sum_sub_distrib, sum_neg_distrib] using e

theorem normalized_pin {A : I → Column J} (h : ∀ i, (A i).Valid)
    (hn : ∑ i, (A i).mass = 1) (U : Finset J) :
    (profile A U - profile A Uᶜ) ^ 2 ≤ -profile A U - profile A Uᶜ := by
  simpa only [hn, one_mul] using aggregate_pin h U

end CHSH.Centered
