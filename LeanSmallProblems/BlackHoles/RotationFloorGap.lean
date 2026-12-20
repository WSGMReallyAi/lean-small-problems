module
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Tactic

/-! # Exceptional masses from the quadratic truncation bound -/
@[expose] public section
noncomputable section
namespace RotationFloorGap
open Set MeasureTheory
open scoped ENNReal NNReal

theorem cut {H r s N v : ℝ} (hr : 0 < r) (hn : 0 < N) (hn' : N ≤ 1)
    (hs : 0 ≤ s) (h : s ≤ N * (r - H)) (he : N ^ 2 * r * v = s ^ 2) :
    N * v ≤ (r - H) ^ 2 / r := by
  have hm := pow_le_pow_left₀ hs h 2
  have hh : N ^ 2 * (r - H) ^ 2 ≤ N * (r - H) ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  rw [le_div_iff₀ hr]
  apply le_of_mul_le_mul_left _ hn
  nlinarith only [hm, he, hh]

theorem sqrtScale {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    (y ^ 2 - x ^ 2) ^ 2 / y ^ 2 ≤ 4 * (y - x) ^ 2 := by
  have yp := hx.trans_le hy
  rw [div_le_iff₀ (by positivity)]
  have h : (y + x) ^ 2 ≤ 4 * y ^ 2 := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (y - x))]

def Flat (E : ℝ → ℝ) : Set ℝ :=
  {x | 0 < x ∧ ∀ r > x ^ 2, E r - E (x ^ 2) ≤ (r - x ^ 2) ^ 2 / r}

theorem quadratic {E : ℝ → ℝ} (hm : MonotoneOn E (Ioi 0)) {x y : ℝ}
    (hx : x ∈ Flat E) (hy : y ∈ Flat E) :
    dist (E (x ^ 2)) (E (y ^ 2)) ≤ 4 * dist x y ^ 2 := by
  have aux : ∀ a ∈ Flat E, ∀ b > a,
      dist (E (a ^ 2)) (E (b ^ 2)) ≤ 4 * dist a b ^ 2 := by
    intro a ha b hb
    obtain ⟨hp, hq⟩ := ha
    have h : a ^ 2 < b ^ 2 := by nlinarith
    have h' : 0 < a ^ 2 := by positivity
    have he := hm (mem_Ioi.mpr h') (mem_Ioi.mpr (h'.trans h)) h.le
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr he), sq_abs]
    nlinarith only [(hq _ h).trans (sqrtScale hp hb.le)]
  rcases lt_trichotomy x y with h|h|h
  · exact aux x hx y h
  · subst y
    simp
  · rw [dist_comm, dist_comm x]
    exact aux y hy x h

theorem holder {E : ℝ → ℝ} (hm : MonotoneOn E (Ioi 0)) :
    HolderOnWith 4 2 (fun x => E (x ^ 2)) (Flat E) := by
  intro x hx y hy
  have h := ENNReal.ofReal_le_ofReal (quadratic hm hx hy)
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (dist_nonneg)] at h
  rw [edist_dist, edist_dist]
  norm_num at h ⊢
  exact h

theorem exceptional {E : ℝ → ℝ} {B : Set ℝ} (hm : MonotoneOn E (Ioi 0))
    (hB : ∀ m ∈ B, ∃ H > 0, E H = m ∧ ∀ r > H, E r - m ≤ (r - H) ^ 2 / r) :
    dimH B ≤ 1 / 2 := by
  have hsub : B ⊆ (fun x => E (x ^ 2)) '' Flat E := by
    intro m h
    obtain ⟨H,hp,he,hq⟩ := hB m h
    refine ⟨√H, ⟨Real.sqrt_pos.mpr hp, ?_⟩, ?_⟩
    · rw [Real.sq_sqrt hp.le, he]
      exact hq
    · simpa only [Real.sq_sqrt hp.le] using he
  have hdim : dimH (Flat E) ≤ 1 := (dimH_mono (subset_univ _)).trans_eq Real.dimH_univ
  refine (dimH_mono hsub).trans (((holder hm).dimH_image_le (by norm_num)).trans ?_)
  simp only [ENNReal.coe_ofNat, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hdim (by positivity)

end RotationFloorGap
