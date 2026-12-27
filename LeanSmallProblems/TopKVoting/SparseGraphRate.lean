module

public import LeanSmallProblems.TopKVoting.SparseTailPrice

/-! # Integrating the optimal degree charge at a triangular edge constraint -/

@[expose] public section
noncomputable section
open Finset Real
namespace TopKVoting.SparseGraphRate

def gain (t : ℝ) := 2*t - t/(2*(1-t))
def slope (t : ℝ) := 2 - 1/(2*(1-t)^2)
def rate (t : ℝ) := 3*(1-t)/(2-t)
def primitive (t : ℝ) := 6*t + 9/2*log (2-t) + 3/2*log (1-t)
def constant : ℝ := 3 + 9/2*log 3 - 21/2*log 2

lemma gain_deriv {t : ℝ} (ht : t ≤ 1 / 2) : HasDerivAt gain (slope t) t := by
  have hd : 0 < 1-t := by linarith
  have h := hasDerivAt_id' t
  have hu := ((hasDerivAt_const t (1:ℝ)).sub h).const_mul 2
  have he := (h.const_mul 2).sub (h.div hu (by dsimp; positivity))
  refine he.congr_deriv ?_
  simp only [Pi.sub_apply]
  unfold slope
  field_simp
  ring

lemma primitive_deriv {t : ℝ} (ht : t ≤ 1 / 2) :
    HasDerivAt primitive (rate t * slope t) t := by
  have hd : 0 < 1-t := by linarith
  have hd' : 0 < 2-t := by linarith
  have h := hasDerivAt_id' t
  have h₁ := ((hasDerivAt_const t (1:ℝ)).sub h).log hd.ne'
  have h₂ := ((hasDerivAt_const t (2:ℝ)).sub h).log hd'.ne'
  have he := ((h.const_mul 6).add (h₂.const_mul (9/2))).add (h₁.const_mul (3/2))
  refine he.congr_deriv ?_
  simp only [Pi.sub_apply]
  unfold slope rate
  field_simp
  ring

lemma slope_nonneg {t : ℝ} (ht : t ≤ 1 / 2) : 0 ≤ slope t := by
  have hd : 0 < 1-t := by linarith
  rw [slope,sub_nonneg,div_le_iff₀ (by positivity)]
  nlinarith

lemma anti {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 1 / 2) : rate t ≤ rate s := by
  rw [rate,rate,div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

lemma ge_one {t : ℝ} (ht : t ≤ 1 / 2) : 1 ≤ rate t := by
  rw [rate,le_div_iff₀ (by linarith)]
  linarith

theorem change {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 1 / 2) :
    gain s ≤ gain t ∧ rate t * (gain t - gain s) ≤ primitive t - primitive s := by
  have hg : MonotoneOn gain (Set.Icc s t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc s t)
    · exact fun z hz => (gain_deriv (hz.2.trans ht)).continuousAt.continuousWithinAt
    · exact fun z hz =>
        by
          have hzt := (Set.mem_Icc.mp (interior_subset hz)).2.trans ht
          exact (gain_deriv hzt).differentiableAt.differentiableWithinAt
    intro z hz
    have h := (Set.mem_Icc.mp (interior_subset hz)).2.trans ht
    rw [(gain_deriv h).deriv]
    exact slope_nonneg h
  refine ⟨hg (Set.left_mem_Icc.mpr hst) (Set.right_mem_Icc.mpr hst) hst,?_⟩
  let f z := primitive z - rate t * gain z
  have hf (z : ℝ) (hz : z ∈ Set.Icc s t) :
      HasDerivAt f (rate z * slope z - rate t * slope z) z :=
    (primitive_deriv (hz.2.trans ht)).sub ((gain_deriv (hz.2.trans ht)).const_mul _)
  have hm : MonotoneOn f (Set.Icc s t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc s t)
    · exact fun z hz => (hf z hz).continuousAt.continuousWithinAt
    · exact fun z hz => (hf z (interior_subset hz)).differentiableAt.differentiableWithinAt
    intro z hz
    have hu : z ∈ Set.Icc s t := interior_subset hz
    rw [(hf z hu).deriv,← sub_mul]
    exact mul_nonneg (sub_nonneg.mpr (anti hu.2 ht)) (slope_nonneg (hu.2.trans ht))
  have hv := hm (Set.left_mem_Icc.mpr hst) (Set.right_mem_Icc.mpr hst) hst
  dsimp [f] at hv
  linarith only [hv]

lemma constant_eq : primitive (1/2) - primitive 0 = constant := by
  have hn : log (2-1/2) = log 3 - log 2 := by
    rw [show (2:ℝ)-1/2 = 3/2 by norm_num,log_div (by norm_num) (by norm_num)]
  have hm : log (1-1/2) = -log 2 := by
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num,log_div (by norm_num) (by norm_num),log_one,zero_sub]
  simp only [primitive,constant,hn,hm,sub_zero,log_one]
  ring

lemma constant_lt : constant < 66571/100000 := by
  unfold constant
  linarith only [log_two_gt_d9,log_three_lt_d9]

variable {A : Type} [Fintype A]

theorem estimate (x z : A → ℝ) (hx : ∀ a, 0 ≤ x a)
    (hz : ∀ a, 0 ≤ z a ∧ z a ≤ 1 / 2)
    (b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : ∀ t, 0 < t → t ≤ 1 / 2 →
      ∑ a ∈ univ.filter (fun a => t ≤ z a), x a ≤ b + c * (rate t - 1)) :
    (∑ a, x a * gain (z a)) ≤ b/2 + c * (constant - 1/2) := by
  let H t := b * gain t + c * (primitive t - gain t)
  have he : H (1/2) - H 0 = b/2 + c * (constant - 1/2) := by
    rw [← constant_eq]
    dsimp [H,gain]
    ring
  rw [← he]
  refine SparseTailPrice.tail x z hx _ (by norm_num) hz gain _ H (by norm_num [gain]) ht ?_
  intro s t _ hst ht
  obtain ⟨hg,hl⟩ := change hst ht
  have hi : (b + c * (rate t - 1)) * (gain t - gain s) ≤ H t - H s := by
    unfold H
    linarith only [mul_le_mul_of_nonneg_left hl hc]
  exact ⟨hg,(mul_nonneg (add_nonneg hb (mul_nonneg hc (sub_nonneg.mpr (ge_one ht))))
    (sub_nonneg.mpr hg)).trans hi,hi⟩

end TopKVoting.SparseGraphRate
