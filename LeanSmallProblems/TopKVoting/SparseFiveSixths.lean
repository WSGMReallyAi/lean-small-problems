module

public import LeanSmallProblems.TopKVoting.HalfLayers
public import LeanSmallProblems.TopKVoting.SparseRate

/-! # The sparse coefficient for general radii is strictly below one -/

@[expose] public section
noncomputable section
open Filter Topology Real
namespace TopKVoting.SparseFiveSixths
open ReportFraction

variable {N : ℕ} {y : ℝ}

/-- Lower envelope from N copies. The half-layer refinement is independent of N. -/
theorem copies (hN : 1 ≤ N) (hy : y * N < 1) :
    3 - 10*(N+1 : ℝ)/(N*(12*N+5 : ℝ)) ≤ F (1-y) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  let f : ℝ → ℝ := fun t =>
    1 + 2 * (((N:ℝ)^2 - N * (t^2/36) - (5/12+t/18)) / (N * (N+(5/12+t/18))))
  have hcont : ContinuousAt f 0 := by
    unfold f
    fun_prop (disch := positivity)
  have hlim : Tendsto (fun m : ℕ => f (1 / (m:ℝ))) atTop (𝓝 (f 0)) :=
    hcont.tendsto.comp tendsto_one_div_atTop_nhds_zero_nat
  have he : 3 - 10*(N+1 : ℝ)/(N*(12*N+5 : ℝ)) = f 0 := by
    unfold f
    field_simp
    ring
  rw [he]
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  let : NeZero m := ⟨hm.ne'⟩
  have hb := (HalfLayers.family m).envelope hN (by positivity) hy
  unfold f
  rw [show (1/(m:ℝ))^2/36 = 1/(36*(m:ℝ)^2) by ring,
    show (1/(m:ℝ))/18 = 1/(18*(m:ℝ)) by ring]
  exact hb

lemma choose_copies (hy : 0 < y) (hs : y < 1) :
    ∃ N : ℕ, 1 ≤ N ∧ y * N < 1 ∧ 1-y ≤ y * N := by
  have hceil : 1 < ⌈1/y⌉₊ := by
    rw [Nat.lt_ceil,Nat.cast_one,lt_div_iff₀ hy]
    simpa
  refine ⟨⌈1/y⌉₊ - 1,by omega,?_⟩
  rw [Nat.cast_sub hceil.le,Nat.cast_one]
  have h1 := (le_div_iff₀ hy).mp (le_refl (1/y))
  have h2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/y)
  have h3 := (div_le_iff₀ hy).mp (Nat.le_ceil (1/y))
  constructor <;> linarith [mul_lt_mul_of_pos_left h2 hy]

/-- Explicit bound valid for all reporting floors strictly between zero and one. -/
theorem quotient (hy : 0 < y) (hs : y < 1) :
    (3 - F (1-y))/y ≤ 10/((1-y)*(12-7*y)) := by
  obtain ⟨N,hN,hu,hl⟩ := choose_copies hy hs
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hc := copies hN hu
  have hd : 0 < 1-y := by linarith
  have he : 0 < 12-7*y := by linarith
  have he' : (N+1:ℝ)*(12-7*y) ≤ 12*N+5 := by linarith
  rw [div_le_iff₀ hy]
  apply le_trans (show 3-F (1-y) ≤ 10*(N+1:ℝ)/(N*(12*N+5:ℝ)) by linarith)
  rw [div_le_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hd he)]
  linarith [mul_le_mul_of_nonneg_left he' hd.le, mul_le_mul_of_nonneg_right hl
    (show (0:ℝ) ≤ 12*N+5 by positivity)]

theorem band {a b : ℝ} (ha : 0 < a) (ha' : a < 2 * exp (-1)) (hb : 5 / 6 < b) :
    ∀ᶠ y : ℝ in 𝓝[>] 0, a ≤ (3 - F (1-y))/y ∧ (3 - F (1-y))/y ≤ b := by
  have hc : ContinuousAt (fun y : ℝ => 10/((1-y)*(12-7*y))) 0 := by
    fun_prop (disch := norm_num)
  have ht := hc.continuousWithinAt (s := Set.Ioi 0)
  have hl : (10:ℝ)/((1-0)*(12-7*0)) < b := by linarith
  filter_upwards [SparseRate.band ha ha' (by norm_num : (1:ℝ) < 2), self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    ht.tendsto.eventually (gt_mem_nhds hl)] with y h hy hs hu
  exact ⟨h.1,(quotient hy hs).trans hu.le⟩

end TopKVoting.SparseFiveSixths
