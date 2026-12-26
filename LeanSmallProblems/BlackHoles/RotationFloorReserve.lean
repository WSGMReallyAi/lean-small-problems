module
public import LeanSmallProblems.BlackHoles.RotationFloorInverse
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # A wider inverse window with room for insertions
Analytic ramp bounds and the normalization are in notes/rotation-rate.md.
-/
@[expose] public section
noncomputable section
namespace RotationFloorReserve
open Real Set

theorem sineBound : sin (24 / 25) < 41 / 50 := by
  have h : 3 / 10 < sin (61 / 200) := by
    linarith [sin_ge_sub_cube (show (0 : ℝ) ≤ 61 / 200 by norm_num)]
  have h' := antitoneOn_cos (show 61 / 100 ∈ Icc (0 : ℝ) π from
    ⟨by norm_num, by linarith [pi_gt_three]⟩)
    (show π / 2 - 24 / 25 ∈ Icc (0 : ℝ) π from
    ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩) (by linarith [pi_gt_d2])
  rw [cos_pi_div_two_sub, show (61 : ℝ) / 100 = 2 * (61 / 200) by norm_num,
    cos_two_mul'] at h'
  nlinarith [sin_sq_add_cos_sq (61 / 200)]

/-- All target loads from 0.949 to 1 are attainable with barrier
half - width at least 24 / 25. -/
theorem width {x y : ℝ} (lo : 949 / 1000 ≤ x) (hi : x ≤ 1)
    (p : 7 / 25 ≤ y) (q : y ≤ 5601 / 20000) :
    24 / 25 < arcsin x - arcsin y := by
  have u : 959 / 1000 ≤ cos (arcsin y) := by
    rw [cos_arcsin]
    exact le_sqrt_of_sq_le (by nlinarith)
  have v : cos (arcsin x) ≤ 316 / 1000 := by
    rw [cos_arcsin]
    exact sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have a : sin (24 / 25) < sin (arcsin x - arcsin y) := by
    rw [sin_sub, sin_arcsin (by linarith : -1 ≤ x) hi,
      sin_arcsin (by linarith : -1 ≤ y) (by linarith)]
    nlinarith only [sineBound, mul_le_mul lo u (by norm_num) (by linarith),
      mul_le_mul v q (by linarith) (by norm_num)]
  by_contra! k
  exact a.not_ge (monotoneOn_sin
    ⟨by linarith [pi_pos, arcsin_le_arcsin (show y ≤ x by linarith)], by linarith [pi_gt_three]⟩
    ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩ k)

theorem loss {y z : ℝ} (p : 7 / 25 ≤ y) (q : y ≤ 5601 / 20000)
    (lo : 0 ≤ z) (hi : z ≤ 5321 / 20000) :
    279 / 20000 ≤ arcsin y - arcsin z := by
  have a := abs_sin_sub_sin_le (arcsin y) (arcsin z)
  rw [sin_arcsin (by linarith : -1 ≤ y) (by linarith),
    sin_arcsin (by linarith : -1 ≤ z) (by linarith),
    abs_of_nonneg (sub_nonneg.mpr (arcsin_le_arcsin (by linarith : z ≤ y)))] at a
  linarith [(abs_le.mp a).2]

theorem angleReserve {a b : ℝ} (hb : 0 ≤ b) (ha : a ≤ π / 2)
    (space : 279 / 20000 ≤ a - b) (large : 949 / 1000 ≤ sin a) :
    1 - sin a ≤ 299 / 25 * (sin a - sin b) := by
  have lt : b < a := by linarith
  have ca := cos_nonneg_of_mem_Icc (show a ∈ Icc (-(π / 2)) (π / 2)
    from ⟨by linarith [pi_pos], ha⟩)
  have k : 1 - sin a ≤ 1 / 6 * cos a := by
    nlinarith [sin_sq_add_cos_sq a, sin_le_one a,
      mul_nonneg (sub_nonneg.mpr large) (sub_nonneg.mpr (sin_le_one a))]
  obtain ⟨x, hx, eq⟩ := exists_hasDerivAt_eq_slope sin cos lt continuous_sin.continuousOn
    (fun x _ => hasDerivAt_sin x)
  have low : cos a ≤ cos x := antitoneOn_cos
    ⟨hb.trans hx.1.le, by linarith [hx.2, pi_pos]⟩
    ⟨hb.trans lt.le, by linarith [pi_pos]⟩ hx.2.le
  rw [eq, le_div_iff₀ (sub_pos.mpr lt)] at low
  nlinarith [mul_le_mul_of_nonneg_left space ca]

theorem throughPrefix {G : ℝ → ℝ} (inc : MonotoneOn G (Icc 0 1))
    (conc : ConcaveOn ℝ (Icc 0 1) G) {x z : ℝ} (hx : x ≤ 1)
    (hz : 0 ≤ z) (step : 1 - x ≤ 299 / 25 * (x - z)) :
    G 1 - G x ≤ 299 / 25 * (G x - G z) := by
  have h : z ∈ Icc (0 : ℝ) 1 := ⟨hz, by linarith⟩
  have a := conc.2 (right_mem_Icc.mpr zero_le_one) h
    (show (0 : ℝ) ≤ 25 / 324 by norm_num) (show (0 : ℝ) ≤ 299 / 324 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul] at a
  have b := inc (show 25 / 324 * 1 + 299 / 324 * z ∈ Icc (0 : ℝ) 1 from
    ⟨by linarith, by linarith⟩) (show x ∈ Icc (0 : ℝ) 1 from
    ⟨by linarith, hx⟩) (by linarith)
  linarith

/-- The transfer estimate for an arbitrary concave prefix. -/
theorem renew {G : ℝ → ℝ} (inc : MonotoneOn G (Icc 0 1))
    (conc : ConcaveOn ℝ (Icc 0 1) G) {x y z : ℝ}
    (lo : 949 / 1000 ≤ x) (hi : x ≤ 1)
    (p : 7 / 25 ≤ y) (q : y ≤ 5601 / 20000)
    (hz : 0 ≤ z) (uz : z ≤ 5321 / 20000) :
    G 1 - G x ≤ 299 / 25 * (G x - G (sin (arcsin x - arcsin y + arcsin z))) := by
  have w := width lo hi p q
  have nz := arcsin_nonneg.mpr hz
  have h := loss p q hz uz
  have b : 0 ≤ arcsin x - arcsin y + arcsin z := by linarith
  have a := arcsin_le_pi_div_two x
  have e := sin_arcsin (by linarith : -1 ≤ x) hi
  have k := angleReserve b a (by linarith) (by rwa [e])
  rw [e] at k
  exact throughPrefix inc conc hi (sin_nonneg_of_nonneg_of_le_pi b (by linarith [pi_pos])) k

/-- After any finite number of small insertions, the final adjustable
load reaches the next prescribed mass and restores the induction budget. -/
theorem land {G : ℝ → ℝ} {old goal : ℝ}
    (cont : ContinuousOn G (Icc (949 / 1000) 1))
    (inc : MonotoneOn G (Icc 0 1))
    (conc : ConcaveOn ℝ (Icc 0 1) G)
    (lt : goal < old) (room : G (949 / 1000) ≤ goal)
    (spent : 300 * (old - G 1) ≤ old - goal)
    {y z : ℝ} (p : 7 / 25 ≤ y) (q : y ≤ 5601 / 20000)
    (hz : 0 ≤ z) (uz : z ≤ 5321 / 20000) :
    ∃ x ∈ Icc (949 / 1000) 1, G x = goal ∧ 24 / 25 < arcsin x - arcsin y ∧
      old - goal ≤ 12 * (goal - G (sin (arcsin x - arcsin y + arcsin z))) := by
  obtain ⟨x, hx, hit⟩ := intermediate_value_Icc (by norm_num) cont
    (show goal ∈ Icc (G (949 / 1000)) (G 1) from ⟨room, by linarith⟩)
  refine ⟨x, hx, hit, width hx.1 hx.2 p q, ?_⟩
  have r := renew inc conc hx.1 hx.2 p q hz uz
  rw [hit] at r
  linarith

end RotationFloorReserve
