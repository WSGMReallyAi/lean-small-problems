module
public import LeanSmallProblems.BlackHoles.RotationFloorReset

/-! # Excluding the first downward crossing of the ratio
See notes/rotation-critical.md for the radial hypotheses and analytic steps.
-/
@[expose] public section
noncomputable section
namespace RotationFloorLongMargin
open Set Real Finset

/-- Z and L are primitives of the positive contribution and loss,
both multiplied by exp t. -/
theorem band {Q q Z z L l : ℝ → ℝ} {a b : ℝ} (lt : a < b)
    (cq : ContinuousOn Q (Icc a b)) (cz : ContinuousOn Z (Icc a b))
    (cl : ContinuousOn L (Icc a b))
    (dq : ∀ t ∈ Ioo a b, HasDerivAt Q (q t) t)
    (dz : ∀ t ∈ Ioo a b, HasDerivAt Z (z t) t)
    (dl : ∀ t ∈ Ioo a b, HasDerivAt L (l t) t)
    (step : ∀ t ∈ Ioo a b, z t - l t ≤ exp t * (q t + (Q t - 1))) :
    exp a * (Q a - 1) + (Z b - Z a) - (L b - L a) ≤ exp b * (Q b - 1) := by
  obtain ⟨x, hx, eq⟩ := exists_hasDerivAt_eq_slope
    (fun t => exp t * (Q t - 1) - Z t + L t)
    (fun t => exp t * (Q t - 1) + exp t * q t - z t + l t)
    lt (((continuous_exp.continuousOn.mul (cq.sub continuousOn_const)).sub cz).add cl)
    (fun t ht => ((((Real.hasDerivAt_exp t).mul ((dq t ht).sub_const 1)).sub
      (dz t ht)).add (dl t ht)))
  have h : 0 ≤ exp x * (Q x - 1) + exp x * q x - z x + l x := by
    linarith [step x hx]
  rw [eq, le_div_iff₀ (sub_pos.mpr lt)] at h
  linarith

theorem first {Q q Z z L l : ℝ → ℝ} {a b : ℝ} (lt : a < b)
    (cq : ContinuousOn Q (Icc a b)) (cz : ContinuousOn Z (Icc a b))
    (cl : ContinuousOn L (Icc a b)) (start : 2 ≤ Q a)
    (dq : ∀ t ∈ Ioo a b, HasDerivAt Q (q t) t)
    (dz : ∀ t ∈ Ioo a b, HasDerivAt Z (z t) t)
    (dl : ∀ t ∈ Ioo a b, HasDerivAt L (l t) t)
    (step : ∀ t ∈ Ioo a b, Q t ≤ 2 → z t - l t ≤ exp t * (q t + (Q t - 1)))
    (cost : ∀ t ∈ Ico a b, L b - L t < exp t + (Z b - Z t)) : 1 < Q b := by
  by_contra! small
  let S := Icc a b ∩ Q ⁻¹' ({2} : Set ℝ)
  have hs : IsCompact S := isCompact_Icc.of_isClosed_subset
    (cq.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨w, hw, ew⟩ := intermediate_value_Icc' lt.le cq
    (show (2 : ℝ) ∈ Icc (Q b) (Q a) from ⟨by linarith, start⟩)
  obtain ⟨x, hx, last⟩ := hs.exists_isMaxOn (show S.Nonempty from ⟨w, hw, ew⟩)
    (continuousOn_id : ContinuousOn (fun t : ℝ => t) S)
  have hq : Q x = 2 := hx.2
  have xb : x < b := hx.1.2.lt_of_ne (fun h => by rw [h] at hq; linarith)
  have sub : Icc x b ⊆ Icc a b := Icc_subset_Icc_left hx.1.1
  have inner : Ioo x b ⊆ Ioo a b := Ioo_subset_Ioo_left hx.1.1
  have bound : ∀ y ∈ Ioo x b, Q y ≤ 2 := by
    intro y hy
    by_contra! big
    obtain ⟨s, hs', es⟩ := intermediate_value_Icc' hy.2.le
      (cq.mono (Icc_subset_Icc_left (inner hy).1.le))
      (show (2 : ℝ) ∈ Icc (Q b) (Q y) from ⟨by linarith, big.le⟩)
    have h : s ≤ x := last (show s ∈ S from ⟨sub ⟨hy.1.le.trans hs'.1, hs'.2⟩, es⟩)
    linarith [hs'.1, hy.1]
  have k := band xb (cq.mono sub) (cz.mono sub) (cl.mono sub)
    (fun t h => dq t (inner h)) (fun t h => dz t (inner h)) (fun t h => dl t (inner h))
    (fun t h => step t (inner h) (bound t h))
  rw [hq] at k
  linarith [cost x ⟨hx.1.1, xb⟩, mul_nonpos_of_nonneg_of_nonpos (exp_pos b).le
    (show Q b - 1 ≤ 0 by linarith)]

end RotationFloorLongMargin
