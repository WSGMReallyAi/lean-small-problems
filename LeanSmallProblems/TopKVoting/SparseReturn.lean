module

public import LeanSmallProblems.TopKVoting.SparseExtract
public import LeanSmallProblems.TopKVoting.SparseCopyRate

/-! # Returning an arbitrary free-block bound to the original finite problem

The support price absorbs a small deficit of total retained voting
weight. This avoids adding any names and uniformizes the limit over
all reporting fractions at once.
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology
namespace TopKVoting.SparseReturn
open SparseFailure SparseRetention SparseExtract SparseBlock SparseSlope SparseCopyRate
open Mixed ReportFraction Paper

variable {c u y : ℝ}

lemma pricing (hc : 0 < c) (hun : SparseCover.Uniform c) :
    ∃ r, 0 ≤ r ∧ r ≤ 1 - c ∧ price c (2 * c) r := by
  have h := uniform_iff hc (show 0 ≤ 2*c by positivity)
  rw [show (2*c)^2 / (4*c) = c by field_simp;ring,
    show 1+c-2*c = 1-c by ring] at h
  exact h.mp hun

lemma support {r : ℝ} (hr : price c (2 * c) r) (P : Block) (hy : 0 < y) :
    (2 * c + r) * P.W - r * P.b - c * P.T * y ≤ P.E / y := by
  have h := hr (P.scale (show 0 ≤ 1/y by positivity))
  rw [SparseSlope.cost,delta,Block.scale_E,Block.scale_T,Block.scale_W,Block.scale_b] at h
  have ht := mul_nonneg hy.le h
  field_simp at ht ⊢
  linarith only [ht]

lemma consequence {k n : ℕ} [NeZero n] {σ : Profile k n} (P : Model σ u)
    (hc : 0 < c) (hun : SparseCover.Uniform c) (hy : 0 < y)
    (hv : y ≤ (k : ℝ) / n) (hl : 1 ≤ -log u) :
    c - (1 + c) * loss u ≤ u / (1 - u) / y := by
  obtain ⟨r,hr,hs,hp⟩ := pricing hc hun
  have he := (support hp (block P) hy).trans (div_le_div_of_nonneg_right (energy P) hy.le)
  rw [height,total,size] at he
  have hk : 0 < (k:ℝ) := by exact_mod_cast P.hk
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have ht : c*((n:ℝ)/k)*y ≤ c := by
    have ht' := mul_le_mul_of_nonneg_left hv (show 0 ≤ c*((n:ℝ)/k) by positivity)
    rw [show c*((n:ℝ)/k)*(k/n) = c by field_simp] at ht'
    exact ht'
  have h0 : 0 ≤ loss u := add_nonneg P.hu.le (div_nonneg (by norm_num) (by linarith))
  linarith only [he,ht,mul_le_mul_of_nonneg_left (kept P hl) (show 0 ≤ 2*c+r by positivity),
    mul_le_mul_of_nonneg_right hs h0]

/-- A finite sufficient condition for a uniform performance guarantee. -/
theorem finite (hc : 0 < c) (hun : SparseCover.Uniform c) (hy : 0 < y) (hy' : y ≤ 1)
    (hu : 0 < u) (hu' : u < 1) (hl : 1 ≤ -log u)
    (h : u / (1 - u) / y < c - (1 + c) * loss u) :
    F (1 - y) ≤ 3 - 2 * u := by
  unfold F
  rw [sub_sub_cancel]
  apply csSup_le ⟨_,member hy'⟩
  rintro _ ⟨k,n,hn,hk,hkn,hv,rfl⟩
  apply (attained hk hkn).2
  refine ⟨by linarith,?_⟩
  intro σ
  by_contra bad
  obtain ⟨P⟩ := from_failure hk hu hu' bad
  exact h.not_ge (consequence P hc hun hy hv hl)

lemma vanishing : Tendsto loss (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun u : ℝ => 1-log u) (𝓝[>] 0) atTop := by
    apply tendsto_atTop.mpr
    intro t
    filter_upwards [tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (1-t))] with y hy
    linarith
  have hx : Tendsto (fun u : ℝ => (2:ℝ)/(1-log u)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop h
  have h0 : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa only [add_zero] using! h0.add hx

theorem eventual (hc : 0 < c) (hun : SparseCover.Uniform c) {a : ℝ} (ha : 0 < a) (ha' : a < c) :
    ∀ᶠ y : ℝ in 𝓝[>] 0, 2 * a ≤ gap y := by
  have ha0 : Tendsto (fun y : ℝ => a*y) (𝓝[>] 0) (𝓝 0) := by
    simpa using! ((continuous_const (y:=a)).mul continuous_id').continuousWithinAt
      (x:=0) (s:=Set.Ioi 0) |>.tendsto
  have hap : Tendsto (fun y : ℝ => a*y) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha0
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact mul_pos ha hy
  have h1 : Tendsto (fun y : ℝ => a/(1-a*y)) (𝓝[>] 0) (𝓝 a) := by
    simpa using! (tendsto_const_nhds (x:=a)).div
      ((tendsto_const_nhds (x:=(1:ℝ))).sub ha0) (by norm_num)
  have h2 : Tendsto (fun y : ℝ => c-(1+c)*loss (a*y)) (𝓝[>] 0) (𝓝 c) := by
    simpa [Function.comp_def] using (tendsto_const_nhds (x:=c)).sub
      ((tendsto_const_nhds (x:=1+c)).mul (vanishing.comp hap))
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)), ha0.eventually (gt_mem_nhds zero_lt_one),
    (tendsto_log_nhdsGT_zero.comp hap).eventually (eventually_le_atBot (-1)),
    h1.eventually_lt h2 ha'] with y hy hs hu hl he
  change 0 < y at hy
  change log (a*y) ≤ -1 at hl
  have h : F (1-y) ≤ 3-2*(a*y) := finite hc hun hy hs.le (mul_pos ha hy) hu (by linarith)
    (by rw [show a*y/(1-a*y)/y = a/(1-a*y) by rw [div_right_comm,mul_div_cancel_right₀ _ hy.ne']]
        exact he)
  rw [SparseCopyRate.gap,le_div_iff₀ hy]
  linarith only [h]

end TopKVoting.SparseReturn
