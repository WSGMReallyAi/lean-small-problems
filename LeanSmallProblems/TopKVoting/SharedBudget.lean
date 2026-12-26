module

public import LeanSmallProblems.TopKVoting.SharedRadius

/-! # Combining the shared and residual prices on a retained electorate -/

@[expose] public section
noncomputable section
open Finset Real Filter Topology
namespace TopKVoting.SharedBudget
open Ballots LogBudget SharedRadius

variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] {k n : ℕ}

/-- Price allocated to a row by the shared part of each world. -/
def credit (t : S → ℝ) (T : S → Finset V) (i : V) :=
  ∑ s, if i ∈ T s then t s else 0

omit [Fintype V] in
lemma credit_nonneg {t : S → ℝ} (T : S → Finset V) (ht : ∀ s, 0 ≤ t s) (i : V) :
    0 ≤ credit t T i := by
  apply sum_nonneg
  intro s _
  split <;> [apply ht; exact le_rfl]

/-- A finite bound from a normalized certificate. V is the retained set
of voters, with their original weights. Gaps and losses are in radius units.
No regularity assumptions on the incidence sets T are needed. -/
theorem bound (b : V → Report k n) (w e : V → ℝ) (loss : V → Fin n → ℝ)
    (gap p : Fin n → ℝ) (t : S → ℝ) (T : S → Finset V) (f : Fin k)
    {h U c y D : ℝ} (hh : 0 < h) (hu : 0 < U) (hc : 0 < c)
    (hy : 0 < y) (hy' : y * n ≤ k) (hkn : 0 < k)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = h) (he : ∀ i, 0 < e i)
    (hm : ∑ i, w i * e i ≤ U)
    (hl : ∀ i a, 0 ≤ loss i a) (hg : ∀ a, 0 < gap a)
    (hbudget : ∀ a, ∑ i, w i * loss i a ≤ gap a)
    (hf : ∀ i, gap (b i f) ≤ e i) (hfloor : ∀ i j, c ≤ loss i (b i j))
    (hp : ∀ a, 0 ≤ p a) (hps : ∑ a, p a = D)
    (ht : ∀ s, 0 ≤ t s) (hts : ∑ s, t s = 1 - D)
    (hcommon : ∀ s, ∀ i ∈ T s, ∀ j ∈ T s, ∃ l, b j l = b i f)
    (hslot : ∀ i (j : Fin k), gap (b i j) ≤ e i + credit t T i + before (b i) p j.val) :
    2 * c * h ^ 2 / ((1 + (1 - D) / (c * h)) * exp (D / (c * h))) ≤ 2 * U / y := by
  have hd : D ≤ 1 := sub_nonneg.mp (hts ▸ (sum_nonneg (s := univ) fun s _ => ht s) :
    0 ≤ 1-D)
  let q (i) := credit t T i + before (b i) p k
  have hq (i) : 0 ≤ q i := by
    have hz := grows (b i) hp (Nat.zero_le k)
    simp only [before,range_zero,sum_empty] at hz
    exact add_nonneg (credit_nonneg T ht i) hz
  have hr (i) := residual (b i) p (loss i) gap (he i) (credit_nonneg T ht i) hc.le hp
    (hl i) hg (hfloor i) (hslot i)
  have hcost (r : Fin n → ℝ) (hn : ∀ a, 0 ≤ r a) :
      ∑ i, w i * (∑ a, r a * (loss i a / gap a)) ≤ ∑ a, r a := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun a _ => ?_
    simp only [mul_left_comm (w _) (r _), ← mul_sum, ← mul_div_assoc, ← sum_div]
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right (hn a) ((div_le_one (hg a)).mpr (hbudget a))
  apply coefficient hc hy hh hu hd
  apply interpolate w e q (credit t T) hh hu hc hy hd hw hs he hq
    (credit_nonneg T ht) hm
  · have hz := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (hr i).2 (hw i)
    have hu' := hcost (fun _ => 1) (fun _ => zero_le_one)
    simp only [one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hu'
    have hz' : (k : ℝ) * c * (∑ i, w i * (1/(e i + q i))) ≤ n := by
      apply le_trans _ (hz.trans hu')
      rw [mul_sum]
      exact sum_le_sum fun i _ => le_of_eq (by unfold q; ring)
    have hk : (0:ℝ) < k := by exact_mod_cast hkn
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ hk
    linarith only [hy', mul_le_mul_of_nonneg_left hz' hy.le]
  · rw [← hts]
    apply pool w e t T ht
    intro s
    apply collision w e (fun i => b i f) loss gap (T s) hw he hl hbudget hf
    intro i hi j hj
    obtain ⟨l,hl'⟩ := hcommon s i hi j hj
    rw [← hl']
    exact hfloor j l
  · rw [← hps, mul_sum]
    apply le_trans _ (hcost p hp)
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hr i).1 (hw i)

/-- Passing from the finite bound to any strict lower bound for the slope. -/
theorem slope {ι : Type*} {l : Filter ι} (c h D U y : ι → ℝ) {d a : ℝ}
    (hc : Tendsto c l (𝓝 1)) (hh : Tendsto h l (𝓝 1)) (hd : Tendsto D l (𝓝 d))
    (hd' : d ≤ 1) (ha : a < 2 / ((2 - d) * exp d))
    (hb : ∀ᶠ i in l, 2 * c i * h i ^ 2 / ((1 + (1 - D i) / (c i * h i)) * exp (D i / (c i * h i))) ≤
      2 * U i / y i) : ∀ᶠ i in l, a < 2 * U i / y i := by
  have hx : (1:ℝ) * 1 ≠ 0 := by norm_num
  have hz := (hc.mul hh)
  have hp := ((tendsto_const_nhds (x := (1:ℝ))).sub hd).div hz hx
  have ht := ((tendsto_const_nhds (x := (2:ℝ))).mul hc |>.mul (hh.pow 2)).div
    (((tendsto_const_nhds (x := (1:ℝ))).add hp).mul
      (Real.continuous_exp.continuousAt.tendsto.comp (hd.div hz hx)))
    (mul_ne_zero (by norm_num; linarith) (exp_pos _).ne')
  simp only [one_pow,mul_one,div_one,show 1+(1-d) = 2-d by ring] at ht
  filter_upwards [ht.eventually (lt_mem_nhds ha),hb] with i hi hi'
  exact lt_of_lt_of_le hi hi'

end TopKVoting.SharedBudget
