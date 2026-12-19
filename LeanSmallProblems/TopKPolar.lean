module

public import LeanSmallProblems.TopKPaper

/-!
# A uniform upper bound for the polar version of top-k voting

Sun and Zhu, arXiv:2607.03564v2, Definitions 2, 4, 5 and §6.
With binary radii the maximum inversion and the suffix minimum are
indicators. We use twice the total distances throughout.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Polar
open Paper Linear

variable {V : Type} {k n : ℕ}

open Classical in
def base (b : Fin k ↪ Fin n) (S : Fin n → Prop) : ℝ :=
  if ∃ c d, Above b c d ∧ ¬ S c ∧ S d then 1 else 0

open Classical in
def gain (b : Fin k ↪ Fin n) (S : Fin n → Prop) (w : Fin n) : ℝ :=
  if ∃ d, S d ∧ (w = d ∨ Above b w d) then 0 else 1

/-- S is the set of cores. The core cost is the minimum cost. -/
def value (σ : Profile k n) (S : Fin n → Prop) (w : Fin n) :=
  ratio (∑ i, (base (σ.report i) S + 2 * gain (σ.report i) S w))
    (∑ i, base (σ.report i) S)

/-- All one-core and all one-noncore metrics. -/
def restricted (σ : Profile k n) (w : Fin n) :=
  (⨆ c, value σ (fun d => d = c) w) ⊔ (⨆ c, value σ (fun d => d ≠ c) w)

def W (k n : ℕ) := ⨆ σ : Profile k n, ⨅ w, restricted σ w

def bound : ℝ := 869 / 250

lemma base_nonneg (b : Fin k ↪ Fin n) (S : Fin n → Prop) : 0 ≤ base b S := by
  unfold base
  split <;> norm_num

lemma gain_nonneg (b : Fin k ↪ Fin n) (S : Fin n → Prop) (w : Fin n) :
    0 ≤ gain b S w := by
  unfold gain
  split <;> norm_num

lemma enough (σ : Profile k n) (S : Fin n → Prop) (w : Fin n)
    (h : 500 * (∑ i, gain (σ.report i) S w) ≤ 619 * ∑ i, base (σ.report i) S) :
    value σ S w ≤ ENNReal.ofReal bound := by
  apply (ratio_le (sum_nonneg fun i _ => add_nonneg (base_nonneg _ _)
    (mul_nonneg (by norm_num) (gain_nonneg _ _ _)))
    (sum_nonneg fun i _ => base_nonneg _ _) (by norm_num [bound] : 1 ≤ bound)).mpr
  rw [sum_add_distrib, ← mul_sum, bound]
  linarith only [h]

lemma core (σ : Profile k n) {S : Fin n → Prop} {w : Fin n} (hw : S w) :
    value σ S w ≤ ENNReal.ofReal bound := by
  apply enough
  have h (i : σ.voters) : gain (σ.report i) S w = 0 :=
    ite_eq_left ⟨w, hw, Or.inl rfl⟩
  simp only [h, sum_const_zero, mul_zero]
  exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => base_nonneg _ _)

lemma above_of_missing {b : Fin k ↪ Fin n} {c : Fin n}
    (j : Fin k) (hc : c ∉ univ.map b) : Above b (b j) c :=
  ⟨j, rfl, Or.inr fun ⟨l, hl⟩ => hc (mem_map.mpr ⟨l, mem_univ _, hl⟩)⟩

lemma approval (σ : Profile k n) (hkn : k < n) (w : Fin n)
    (hw : 447 * (Fintype.card σ.voters : ℝ) ≤ 1000 * votes (listed σ.report) w) :
    value σ (fun d => d ≠ w) w ≤ ENNReal.ofReal bound := by
  let S := fun d : Fin n => d ≠ w
  have aux (i : σ.voters) :
      hit (listed σ.report) w i ≤ base (σ.report i) S ∧
      gain (σ.report i) S w ≤ 1 - hit (listed σ.report) w i := by
    by_cases hi : w ∈ listed σ.report i
    · have h : ¬ univ ⊆ listed σ.report i := by
        intro h
        have he := card_le_card h
        simp [listed] at he
        omega
      obtain ⟨c, _, hc⟩ := not_subset.mp h
      have hne : S c := fun e => hc (e.symm ▸ hi)
      obtain ⟨j, _, hj⟩ := mem_map.mp hi
      have ha : Above (σ.report i) w c := hj ▸ above_of_missing j hc
      rw [hit, ite_eq_left hi, base, ite_eq_left ⟨w, c, ha, fun e => e rfl, hne⟩,
        gain, ite_eq_left ⟨c, hne, Or.inr ha⟩]
      norm_num
    · rw [hit, ite_eq_right hi]
      exact ⟨base_nonneg _ _, by unfold gain; split <;> norm_num⟩
  have h₁ := sum_le_sum (s := univ) fun i _ => (aux i).1
  have h₂ := sum_le_sum (s := univ) fun i _ => (aux i).2
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at h₂
  unfold votes at hw
  apply enough
  change 500 * (∑ i, gain (σ.report i) S w) ≤ 619 * ∑ i, base (σ.report i) S
  linarith only [hw, h₁, h₂, Nat.cast_nonneg (α := ℝ) (Fintype.card σ.voters)]

open Classical in
def ahead [Fintype V] (r : V → Fin k ↪ Fin n) (w c : Fin n) :=
  ∑ i, if Above (r i) w c then (1 : ℝ) else 0

def first (r : V → Fin k ↪ Fin n) (hk : 0 < k) (i : V) := r i ⟨0, hk⟩

lemma first_above {r : V → Fin k ↪ Fin n} (hk : 0 < k) {i : V} {c : Fin n}
    (h : first r hk i ≠ c) : Above (r i) (first r hk i) c := by
  refine ⟨⟨0, hk⟩, rfl, ?_⟩
  by_cases he : ∃ l, r i l = c
  · obtain ⟨l, hl⟩ := he
    exact Or.inl ⟨l, hl, Nat.pos_of_ne_zero fun e =>
      h ((congrArg (r i) (Fin.ext e.symm)).trans hl)⟩
  · exact Or.inr he

lemma single (σ : Profile k n) (hk : 0 < k) {w c : Fin n}
    (h : 500 * ((Fintype.card σ.voters : ℝ) - ahead σ.report w c) ≤
      619 * ((Fintype.card σ.voters : ℝ) - firsts (first σ.report hk) c)) :
    value σ (fun d => d = c) w ≤ ENNReal.ofReal bound := by
  classical
  let S := fun d : Fin n => d = c
  have h₁ (i : σ.voters) : 1 - (if first σ.report hk i = c then (1 : ℝ) else 0) ≤
      base (σ.report i) S := by
    split
    · rw [sub_self]; exact base_nonneg _ _
    next he =>
      rw [base, ite_eq_left ⟨_, c, first_above hk he, he, rfl⟩, sub_zero]
  have h₂ (i : σ.voters) : gain (σ.report i) S w ≤
      1 - (if Above (σ.report i) w c then (1 : ℝ) else 0) := by
    split
    next he => rw [gain, ite_eq_left ⟨c, rfl, Or.inr he⟩, sub_self]
    next => unfold gain; split <;> norm_num
  have h₃ := sum_le_sum (s := univ) fun i _ => h₁ i
  have h₄ := sum_le_sum (s := univ) fun i _ => h₂ i
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at h₃ h₄
  apply enough
  exact (mul_le_mul_of_nonneg_left h₄ (by norm_num)).trans
    (h.trans (mul_le_mul_of_nonneg_left h₃ (by norm_num)))

variable [Fintype V]

lemma margins (r : V → Fin k ↪ Fin n) (hk : 0 < k) {w c : Fin n} (hne : w ≠ c) :
    firsts (first r hk) w ≤ ahead r w c ∧
    votes (listed r) w ≤ votes (listed r) c + ahead r w c := by
  classical
  constructor
  · apply sum_le_sum
    intro i _
    by_cases he : first r hk i = w
    · have h := first_above (r := r) (i := i) hk (he ▸ hne : first r hk i ≠ c)
      rw [he] at h
      rw [ite_eq_left he, ite_eq_left h]
    · rw [ite_eq_right he]
      split <;> norm_num
  · unfold votes ahead
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases hi : w ∈ listed r i ∧ c ∉ listed r i
    · obtain ⟨j, _, hj⟩ := mem_map.mp hi.1
      have h : Above (r i) w c := hj ▸ above_of_missing j hi.2
      simp [hit, hi.1, hi.2, h]
    · unfold hit
      split_ifs <;> norm_num
      tauto

/-- Following a violating one-core comparison, the first-place count
increases. After two such comparisons one must be below the approval quota. -/
lemma cap [NeZero n] [Nonempty V] (r : V → Fin k ↪ Fin n) (hk : 0 < k)
    (bad : ∀ w, 447 * (Fintype.card V : ℝ) ≤ 1000 * votes (listed r) w →
      ∃ c, w ≠ c ∧ 619 * ((Fintype.card V : ℝ) - firsts (first r hk) c) <
        500 * ((Fintype.card V : ℝ) - ahead r w c)) (w : Fin n) :
    12 * votes (listed r) w < 11 * (Fintype.card V : ℝ) := by
  let N : ℝ := Fintype.card V
  let F := firsts (first r hk)
  let T := votes (listed r)
  have hn : 0 < N := by unfold N; positivity
  have hF (c : Fin n) : F c ≤ T c := by
    apply sum_le_sum
    intro i _
    by_cases h : first r hk i = c
    · have he : c ∈ listed r i := mem_map.mpr ⟨_, mem_univ _, h⟩
      simp [h, hit, he]
    · rw [ite_eq_right h, hit]
      split <;> norm_num
  have hN (c : Fin n) : F c ≤ N := by
    have h : F c ≤ ∑ _ : V, (1 : ℝ) := by
      apply sum_le_sum
      intro i _
      split <;> norm_num
    simpa [N] using h
  have step (u : Fin n) (hu : 447 * N ≤ 1000 * T u) :
      ∃ c, 500 * F u < 619 * F c - 119 * N ∧
        500 * (T u - T c) < 619 * F c - 119 * N := by
    obtain ⟨c, hne, he⟩ := bad u hu
    obtain ⟨h₁, h₂⟩ := margins r hk hne
    refine ⟨c, ?_, ?_⟩ <;> simp only [F, N, T] <;> linarith only [he, h₁, h₂]
  have hmax (u : Fin n) : 1000 * F u < 447 * N := by
    obtain ⟨b, _, hb⟩ := exists_max_image univ F univ_nonempty
    by_contra! h
    obtain ⟨c, hc, _⟩ := step b (by linarith [hF b, hb u (mem_univ u)])
    linarith only [hc, hb c (mem_univ c), hN c]
  have firstStep (u : Fin n) (hu : 447 * N ≤ 1000 * T u) :
      10000 * F u < 3154 * N := by
    obtain ⟨c, hc, _⟩ := step u hu
    linarith only [hc, hmax c, hn]
  have secondStep (u : Fin n) (hu : 447 * N ≤ 1000 * T u) :
      10000 * F u < 1525 * N ∨ 10000 * T u < 7624 * N := by
    obtain ⟨c, hc, ht⟩ := step u hu
    by_cases h : 447 * N ≤ 1000 * T c
    · left; linarith only [hc, firstStep c h, hn]
    · right; linarith only [ht, h, hmax c, hn]
  change 12 * T w < 11 * N
  by_contra! hw
  -- The margin is nonnegative, even when w is never ranked first.
  have hh : 0 ≤ F w := by unfold F firsts; positivity
  obtain ⟨b, hb, ht'⟩ := step w (by linarith)
  have h' : 447 * N ≤ 1000 * T b := by linarith only [ht', hw, hmax b, hn]
  rcases secondStep b h' with hlow|hlow
  · linarith only [hb, hh, hlow, hn]
  · linarith only [ht', hw, firstStep b h', hlow, hn]

theorem upper [NeZero n] (hk : 0 < k) (hkn : k < n) (hd : 11 * n ≤ 12 * k) :
    W k n ≤ ENNReal.ofReal bound := by
  apply iSup_le
  intro σ
  by_contra! h
  have bad (w : Fin n) (hw : 447 * (Fintype.card σ.voters : ℝ) ≤
      1000 * votes (listed σ.report) w) :
      ∃ c, w ≠ c ∧ 619 * ((Fintype.card σ.voters : ℝ) - firsts (first σ.report hk) c) <
        500 * ((Fintype.card σ.voters : ℝ) - ahead σ.report w c) := by
    by_contra! he
    apply h.not_ge
    apply iInf_le_of_le w
    apply sup_le <;> apply iSup_le <;> intro c
    · by_cases e : w = c
      · exact core σ e
      · exact single σ hk (he c e)
    · by_cases e : w = c
      · subst c; exact approval σ hkn w hw
      · exact core σ e
  obtain ⟨w, hw⟩ := many (k := k) (listed σ.report) (by simp [listed]) ((k : ℝ) / n)
    (by rw [Fintype.card_fin, mul_div_cancel₀ _ (by exact_mod_cast (NeZero.ne n))])
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hq : (11 : ℝ) / 12 ≤ (k : ℝ) / n := by
    rw [div_le_div_iff₀ (by norm_num) hn]
    linarith [show 11 * (n : ℝ) ≤ 12 * k by exact_mod_cast hd]
  linarith only [cap σ.report hk bad w, hw,
    mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (Fintype.card σ.voters))]

end TopKVoting.Polar
