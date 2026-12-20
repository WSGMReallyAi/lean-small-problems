module

public import LeanSmallProblems.TopKVoting.Nonpolar

/-!
# Comparing the two suprema in Sun and Zhu's first question

Use the same biased cost formula on both sides. Match its binary
specialization to the polar indicators, and prove the direction of the
biased-metric reduction needed to transfer the geometric lower bound.
-/

@[expose] public section
noncomputable section

open Finset
namespace TopKVoting.Biased
open Paper

variable {k n : ℕ} [NeZero n]

open Classical in
/-- Twice the baseline distance y in Definition 2. -/
def inversion (b : Fin k ↪ Fin n) (x : Fin n → ℝ) :=
  max 0 (univ.sup' univ_nonempty fun p : Fin n × Fin n =>
    if Above b p.1 p.2 then x p.1 - x p.2 else 0)

open Classical in
def suffix (b : Fin k ↪ Fin n) (x : Fin n → ℝ) (w : Fin n) :=
  (univ.filter fun c => w = c ∨ Above b w c).inf'
    ⟨w, mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩⟩ x

def value (σ : Profile k n) (x : Fin n → ℝ) (w : Fin n) :=
  ratio (∑ i, (inversion (σ.report i) x + 2 * suffix (σ.report i) x w))
    (∑ i, inversion (σ.report i) x)

open Classical in
def binary (S : Fin n → Prop) (c : Fin n) : ℝ := if S c then 0 else 1

lemma inversion_binary (b : Fin k ↪ Fin n) (S : Fin n → Prop) :
    inversion b (binary S) = Polar.base b S := by
  classical
  unfold Polar.base inversion
  split
  next h =>
    obtain ⟨c, d, ha, hc, hd⟩ := h
    apply le_antisymm
    · apply max_le (by norm_num)
      apply sup'_le
      rintro ⟨e, f⟩ _
      simp only [binary]
      split_ifs <;> norm_num
    · apply le_max_of_le_right
      apply le_sup'_of_le _ (mem_univ (c, d))
      simp [ha, binary, hc, hd]
  next h =>
    apply le_antisymm _ (le_max_left _ _)
    apply max_le le_rfl
    apply sup'_le
    rintro ⟨c, d⟩ _
    simp only [binary]
    split_ifs <;> norm_num
    exact h ⟨c, d, by assumption, by assumption, by assumption⟩

omit [NeZero n] in
lemma suffix_binary (b : Fin k ↪ Fin n) (S : Fin n → Prop) (w : Fin n) :
    suffix b (binary S) w = Polar.gain b S w := by
  classical
  unfold Polar.gain suffix
  split
  next h =>
    obtain ⟨c, hc, he⟩ := h
    apply le_antisymm
    · apply (inf'_le _ (mem_filter.mpr ⟨mem_univ c, he⟩)).trans
      simp [binary, hc]
    · apply le_inf'
      intro c _
      unfold binary
      split <;> norm_num
  next h =>
    apply le_antisymm
    · apply (inf'_le _ (mem_filter.mpr ⟨mem_univ w, Or.inl rfl⟩)).trans
      unfold binary
      split <;> norm_num
    · apply le_inf'
      intro c hc
      have hn : ¬ S c := fun he => h ⟨c, he, (mem_filter.mp hc).2⟩
      simp [binary, hn]

def polarW (k n : ℕ) [NeZero n] :=
  ⨆ σ : Profile k n, ⨅ w,
    (⨆ c, value σ (binary fun d => d = c) w) ⊔
      (⨆ c, value σ (binary fun d => d ≠ c) w)

theorem polar_eq : polarW k n = Polar.W k n := by
  simp only [polarW, Polar.W, Polar.restricted, value, Polar.value,
    inversion_binary, suffix_binary]

def worst (σ : Profile k n) (w : Fin n) :=
  ⨆ (x : Fin n → ℝ) (_ : ∀ c, 0 ≤ x c) (_ : ∃ c, x c = 0), value σ x w

def W (k n : ℕ) [NeZero n] := ⨆ σ : Profile k n, ⨅ w, worst σ w

/-- Given a consistent placement, take radii around the comparator.
The baseline decreases, and the winner's excess can only increase. -/
lemma transfer {D : ℝ} (hD : 1 ≤ D) (σ : Profile k n) (w : Fin n)
    (hw : worst σ w ≤ ENNReal.ofReal D)
    {Y : Type} [PseudoMetricSpace Y] (v : σ.voters → Y) (u : Fin n → Y)
    (hc : Consistent σ.report v u) (o : Fin n) :
    cost v (u w) ≤ D * cost v (u o) := by
  classical
  let x := fun c => dist (u c) (u o)
  have hx : ∀ c, 0 ≤ x c := fun _ => dist_nonneg
  have hz : ∃ c, x c = 0 := ⟨o, dist_self _⟩
  have h := iSup_le_iff.mp (iSup_le_iff.mp (iSup_le_iff.mp hw x) hx) hz
  have hbase (i : σ.voters) : 0 ≤ inversion (σ.report i) x := le_max_left _ _
  have hs (i : σ.voters) : 0 ≤ suffix (σ.report i) x w :=
    le_inf' _ _ fun c _ => hx c
  have ha := consistent_iff.mp hc
  have h₁ (i : σ.voters) : inversion (σ.report i) x ≤ 2 * dist (v i) (u o) := by
    apply max_le (by positivity)
    apply sup'_le
    rintro ⟨c, d⟩ _
    change (if Above (σ.report i) c d then x c - x d else 0) ≤ _
    split
    next he =>
      unfold x
      linarith only [ha i c d he, dist_triangle_left (u c) (u o) (v i),
        dist_triangle (v i) (u o) (u d), dist_comm (u o) (u d)]
    next => positivity
  have h₂ (i : σ.voters) :
      dist (v i) (u w) - dist (v i) (u o) ≤ suffix (σ.report i) x w := by
    apply le_inf'
    intro c hmem
    have he : dist (v i) (u w) ≤ dist (v i) (u c) := by
      rcases (mem_filter.mp hmem).2 with rfl | h
      · exact le_rfl
      · exact ha i w c h
    unfold x
    linarith only [he, dist_triangle (v i) (u o) (u c), dist_comm (u o) (u c)]
  have h₃ := sum_le_sum (s := univ) fun i _ => h₁ i
  have h₄ := sum_le_sum (s := univ) fun i _ => h₂ i
  have h₅ := (ratio_le (sum_nonneg fun i _ =>
      add_nonneg (hbase i) (mul_nonneg (by norm_num) (hs i)))
    (sum_nonneg fun i _ => hbase i) hD).mp h
  rw [sum_add_distrib, ← mul_sum] at h₅
  rw [← mul_sum] at h₃
  rw [sum_sub_distrib] at h₄
  unfold cost
  linarith only [h₄, h₅, mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hD)]

lemma guarantee {D : ℝ} (hD : 1 ≤ D) (h : W k n ≤ ENNReal.ofReal D) :
    Guarantee k n D := by
  intro V inst ne r
  let σ : Profile k n := { voters := V, report := r }
  obtain ⟨w, _, hw⟩ := exists_min_image univ (worst σ) univ_nonempty
  have h₁ : worst σ w ≤ ENNReal.ofReal D :=
    (le_iInf fun c => hw c (mem_univ _)).trans (iSup_le_iff.mp h σ)
  exact ⟨w, fun _ _ v u hc o => transfer hD σ w h₁ v u hc o⟩

theorem quantitative (hk : 3 ≤ k) (hkn : k + 3 ≤ n) :
    ENNReal.ofReal (963 / 277) ≤ W k n :=
  Nonpolar.certificate_le hk hkn _ fun _ hD => guarantee hD

/-- Both numerical lower bounds, the polar upper bound and the strict
rational gap. No equality of the two larger values is assumed. -/
theorem bounds (hk : 3 ≤ k) (hkn : k + 3 ≤ n) (hd : 26 * n ≤ 30 * k + 15) :
    polarW k n ≤ ENNReal.ofReal (869 / 250) ∧
    ENNReal.ofReal (869 / 250) < ENNReal.ofReal (963 / 277) ∧
    ENNReal.ofReal (963 / 277) ≤ W k n ∧
    ENNReal.ofReal (963 / 277) ≤ Paper.W k n := by
  rw [polar_eq]
  refine ⟨Polar.upper_dense (by omega) (by omega) (by omega) hd, ?_,
    quantitative hk hkn, Nonpolar.quantitative hk hkn⟩
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 963 / 277)).mpr (by norm_num)

theorem separation_dense (hk : 3 ≤ k) (hkn : k + 3 ≤ n) (hd : 26 * n ≤ 30 * k + 15) :
    polarW k n < W k n := by
  obtain ⟨hu, hgap, hl, _⟩ := bounds hk hkn hd
  exact lt_of_le_of_lt hu (lt_of_lt_of_le hgap hl)

theorem counterexample19 : polarW 16 19 < W 16 19 :=
  separation_dense (by norm_num) (by norm_num) (by norm_num)

theorem separation (hk : 3 ≤ k) (hkn : k + 3 ≤ n) (hd : 11 * n ≤ 12 * k) :
    polarW k n < W k n := by
  rw [polar_eq]
  apply lt_of_le_of_lt (Polar.upper (by omega) (by omega) hd)
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 963 / 277)).mpr
    (by norm_num [Polar.bound])) (quantitative hk hkn)

theorem counterexample : polarW 33 36 < W 33 36 :=
  separation (by norm_num) (by norm_num) (by norm_num)

end TopKVoting.Biased
