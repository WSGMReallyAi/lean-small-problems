module

public import LeanSmallProblems.TopKVoting.HeadGroups
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # First order bounds at the sparse end of the omission interval -/

@[expose] public section
noncomputable section
open Real Filter Topology Finset
namespace TopKVoting.SparseRate
open ReportFraction

/-- Specialize the free parameters of the logarithmic budget. -/
theorem curve {y u : ℝ} (hy : 0 < y) (hy' : y ≤ 1) (hu : 0 < u)
    (hu' : u ≤ exp (-1))
    (h : (if y ≤ exp (-1) then 1 - log y else 1 + exp (-1) / y) ≤
      (1 - u) * (-log u)) : F (1-y) ≤ 3 - 2*u := by
  have hl : 1 ≤ -log u := by
    have := log_le_log hu hu'
    rw [log_exp] at this
    linarith
  have h1 : u < 1 := hu'.trans_lt (exp_lt_one_iff.mpr (by norm_num))
  split at h
  next hs =>
    have hlog := log_le_log hy hs
    rw [log_exp] at hlog
    apply log_bound hy hy' hu h1 hl hy (by linarith : 0 ≤ -log y - 1) (by linarith)
    rw [div_self hy.ne']
    linarith
  next =>
    apply log_bound hy hy' hu h1 hl (exp_pos (-1)) le_rfl (by rw [log_exp];norm_num)
    simpa only [add_zero] using h

theorem band {a b : ℝ} (ha : 0 < a) (ha' : a < 2 * exp (-1)) (hb : 1 < b) :
    ∀ᶠ y : ℝ in 𝓝[>] 0, a ≤ (3 - F (1-y))/y ∧ (3 - F (1-y))/y ≤ b := by
  let c := a/2
  have hc : 0 < c := half_pos ha
  have hc' : c < exp (-1) := by unfold c; linarith
  have hl := log_lt_log hc hc'
  rw [log_exp] at hl
  have ht : Tendsto (fun y : ℝ => c*y * log (c*y)) (𝓝[>] 0) (𝓝 0) := by
    have ht' : Continuous (fun y : ℝ => c*y * log (c*y)) :=
      continuous_mul_log.comp (continuous_const.mul continuous_id)
    simpa using (ht'.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hε : 0 < (2*b-2)/b := div_pos (by linarith) (by linarith)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (exp_pos (-1))), eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 2/3)), eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hε), ht.eventually (lt_mem_nhds (by linarith : 1 + log c < 0))]
    with y hy hy' hsmall he hlog
  change 0 < y at hy
  change 1 + log c < c*y*log (c*y) at hlog
  have hcy : c*y ≤ exp (-1) := (mul_le_of_le_one_right hc.le (by linarith)).trans hc'.le
  have hu := curve hy (by linarith) (mul_pos hc hy) hcy (by
    rw [ite_eq_left hy'.le,log_mul hc.ne' hy.ne']
    rw [log_mul hc.ne' hy.ne'] at hlog
    linarith)
  constructor
  · rw [le_div_iff₀ hy]
    unfold c at hu
    linarith
  · rw [div_le_iff₀ hy]
    apply (HeadGroups.sparse hy hsmall.le).trans
    rw [div_le_iff₀ (by linarith : 0 < 2-y)]
    nlinarith only [mul_le_mul_of_nonneg_left ((lt_div_iff₀ (by linarith : 0 < b)).mp he).le hy.le]

/-- Algebraic part of the extra bound for attacks with a unique zero
and otherwise constant radii. z is the zero law, v the first-place law. -/
theorem collision {A : Type} [Fintype A] (z v : A → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hv : ∀ i, 0 ≤ v i)
    (hs : ∑ i, z i = 1) (hr : ∑ i, v i = 1)
    {G : ℝ} (h : ∀ i, G ≤ (1 - z i) * (1 - v i)) :
    √G ≤ 1 - ∑ i, z i * v i := by
  have ht (i) : z i * v i ≤ (1-√G)/2 * (z i+v i) := by
    have hz' : z i ≤ 1 := (single_le_sum (f := z) (fun a _ => hz a) (mem_univ i)).trans_eq hs
    have hv' : v i ≤ 1 := (single_le_sum (f := v) (fun a _ => hv a) (mem_univ i)).trans_eq hr
    have hb : √G ≤ 1-(z i+v i)/2 := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · linarith
      · nlinarith [sq_nonneg (z i-v i),h i]
    nlinarith only [mul_le_mul_of_nonneg_right hb (add_nonneg (hz i) (hv i)),
      sq_nonneg (z i-v i)]
  have hc := sum_le_sum (s := univ) fun i _ => ht i
  rw [← mul_sum,sum_add_distrib,hs,hr] at hc
  linarith

lemma single {G B y α : ℝ} (hg : 0 ≤ G) (hb : 0 < B) (hy : 0 < y)
    (h : √G ≤ B) (h₁ : α / 2 ≤ 1 - G) (h₂ : y * (1 - α) ≤ 1 - G) :
    G/B ≤ √((1+y)/(1+2*y)) := by
  have h3 : G ≤ (1+y)/(1+2*y) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hy.le,h₂]
  apply le_trans _ (Real.sqrt_le_sqrt h3)
  rw [div_le_iff₀ hb]
  nlinarith only [Real.sq_sqrt hg,mul_le_mul_of_nonneg_left h (sqrt_nonneg G)]

end TopKVoting.SparseRate
