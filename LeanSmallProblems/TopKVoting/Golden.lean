module

public import LeanSmallProblems.TopKVoting.Barrier

/-!
# The exact last-exception threshold for ordered top-k voting

Run a Bucklin-style rule with quota a. Stop at the first depth at which a
candidate reaches the quota. Compare that candidate at this depth with
each opponent at the *previous* depth. This is the q-approval fallback
bargaining rule of Frank and Peters, arXiv:2608.28340v1, §3.2, Theorem 3.
We use a direct sum of distance inequalities in place of fractional assignments.
-/

@[expose] public section
noncomputable section

open Finset
namespace TopKVoting.Golden
open Linear

variable {V X : Type} [PseudoMetricSpace X] {k n s : ℕ}
  {r : V → Fin k ↪ Fin n} {v : V → X} {u : Fin n → X} {w o : Fin n}

def top (r : V → Fin k ↪ Fin n) (s : ℕ) (i : V) :=
  (univ.filter fun j : Fin k => j.val < s).map (r i)

lemma mem_top (hs : s ≤ k) (i : V) (c : Fin n) :
    c ∈ top r s i ↔ rank r i c < s := by
  constructor
  · intro h
    obtain ⟨j, hj, rfl⟩ := mem_map.mp h
    rw [rank_at]
    exact (mem_filter.mp hj).2
  · intro h
    obtain ⟨j, _, rfl⟩ := mem_map.mp ((listed_iff i c).mpr (h.trans_le hs))
    rw [rank_at] at h
    exact mem_map.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩

/-- If i puts w in the first s + 1 places and j does not put o in the
first s, at least one of j's first s + 1 names bridges the two ballots. -/
lemma bridge (hc : Consistent r v u) (hs : s < k) {i j : V}
    (hi : w ∈ top r (s + 1) i) (hj : o ∉ top r s j) :
    extra v u w o i ≤ 2 * dist (v j) (u o) := by
  have hsub : ¬ top r (s + 1) j ⊆ (top r (s + 1) i).erase w := by
    intro h
    have he : (top r (s + 1) i).card = (top r (s + 1) j).card := by simp [top]
    exact (not_le_of_gt (card_erase_lt_of_mem hi)) (he.le.trans (card_le_card h))
  obtain ⟨c, hjc, hic⟩ := not_subset.mp hsub
  have h₁ : dist (v i) (u w) ≤ dist (v i) (u c) := by
    rcases eq_or_ne c w with e|e
    · rw [e]
    · have hw := (mem_top hs i w).mp hi
      exact ranked hc (hw.trans_le hs) (hw.le.trans (le_of_not_gt fun h =>
        hic (mem_erase.mpr ⟨e, (mem_top hs i c).mpr h⟩)))
  have h₂ : dist (v j) (u c) ≤ dist (v j) (u o) := by
    have h := (mem_top hs j c).mp hjc
    have ho := not_lt.mp (mt (mem_top hs.le j o).mpr hj)
    exact ranked hc (h.trans_le hs) ((Nat.le_of_lt_succ h).trans ho)
  unfold extra
  linarith only [h₁, h₂, dist_triangle (v i) (u o) (u c), dist_triangle_left (u o) (u c) (v j)]

variable {a : ℝ}

/-- The winning depth and name depend only on the reported ballots. -/
theorem depth [NeZero n] [Fintype V] [Nonempty V] (r : V → Fin k ↪ Fin n)
    (ha : 0 < a) (hav : a ≤ (k : ℝ) / n) :
    ∃ s < k, ∃ w, Fintype.card V * a ≤ votes (top r (s + 1)) w ∧
      ∀ o, votes (top r s) o < Fintype.card V * a := by
  classical
  have hn := NeZero.pos n
  let P (t : ℕ) := ∃ c, Fintype.card V * a ≤ votes (top r t) c
  have hk : P k := by
    obtain ⟨w, hw⟩ := many (k := k) (top r k)
      (by intro i; simp [top]) ((k : ℝ) / n)
      (by rw [Fintype.card_fin, mul_div_cancel₀ _ (by positivity)])
    exact ⟨w, (mul_le_mul_of_nonneg_left hav (Nat.cast_nonneg _)).trans hw⟩
  have hex : ∃ t, P t := ⟨k, hk⟩
  have h := Nat.find_spec hex
  have hle := Nat.find_min' hex hk
  cases he : Nat.find hex with
  | zero =>
    rw [he] at h
    obtain ⟨w, hw⟩ := h
    have hpos := mul_pos (Nat.cast_pos.mpr (Fintype.card_pos (α := V))) ha
    exact (hpos.not_ge (by simpa [votes, hit, top] using hw)).elim
  | succ s =>
    rw [he] at h hle
    obtain ⟨w, hw⟩ := h
    refine ⟨s, hle, w, hw, fun o => lt_of_not_ge fun ho => ?_⟩
    exact Nat.find_min hex (show s < Nat.find hex by omega) ⟨o, ho⟩

theorem quota [NeZero n] (ha : 0 < a) (hav : a ≤ (k : ℝ) / n)
    (hsize : a ≤ (1 - a) * (1 - a)) (ha' : a ≤ 1) :
    Guarantee k n (2 / a - 1) := by
  intro V inst ne r
  obtain ⟨s, hs, w, hw, hprev⟩ := depth r ha hav
  refine ⟨w, ?_⟩
  intro Y instY v u hc o
  apply two_sets (Q := top r s) _ (fun _ _ => bridge hc hs) ha ha' hw
  · linarith only [mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg (Fintype.card V)),
      mul_le_mul_of_nonneg_right (hprev o).le (sub_nonneg.mpr ha')]
  · intro i hi hj
    have h := (mem_top hs i w).mp hi
    have ho := not_lt.mp (mt (mem_top hs.le i o).mpr hj)
    exact sub_nonpos.mpr (ranked hc (h.trans_le hs) ((Nat.le_of_lt_succ h).trans ho))

/-- Reciprocal of the critical ratio of candidates to reported names. -/
def alpha : ℝ := (3 - Real.sqrt 5) / 2

lemma parameters :
    0 < alpha ∧ alpha ≤ 1 ∧ alpha = (1 - alpha) * (1 - alpha) ∧
    (3 + Real.sqrt 5) / 2 * alpha = 1 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have h₀ := Real.sqrt_nonneg 5
  unfold alpha
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem sharp (hk : 1 ≤ k) (hn : (3 + Real.sqrt 5) / 2 * k ≤ (n : ℝ)) :
    IsLeast {D : ℝ | Guarantee k n D} (2 * n / (k : ℝ) - 1) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn : (k : ℝ) < n := by nlinarith [Real.sqrt_nonneg 5]
  have hn0 : (0 : ℝ) < n := by linarith
  have : NeZero n := ⟨by exact_mod_cast hn0.ne'⟩
  obtain ⟨hp, hle, he, hi⟩ := parameters
  have ha : (k : ℝ) / n ≤ alpha := by
    rw [div_le_iff₀ hn0]
    linarith only [mul_le_mul_of_nonneg_right hn hp.le, congrArg (· * (k : ℝ)) hi]
  refine ⟨?_, fun _ h => lower hk (by exact_mod_cast hkn) h⟩
  rw [← div_div_eq_mul_div]
  apply quota (by positivity) le_rfl _ (ha.trans hle)
  exact ha.trans (he.le.trans (mul_self_le_mul_self (sub_nonneg.mpr hle)
    (sub_le_sub_left ha 1)))

theorem exact_value [NeZero n] (hk : 1 ≤ k) (hn : (3 + Real.sqrt 5) / 2 * k ≤ (n : ℝ)) :
    Paper.W k n = ENNReal.ofReal (2 * n / (k : ℝ) - 1) := by
  apply Paper.exact_of_least _ (sharp hk hn)
  rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [Real.sqrt_nonneg 5]

/-- Uniform upper bound also covering the range below the threshold. -/
theorem upper [NeZero n] (hk : 1 ≤ k) :
    Paper.W k n ≤ ENNReal.ofReal (max (2 + Real.sqrt 5) (2 * n / (k : ℝ) - 1)) := by
  by_cases hn : (3 + Real.sqrt 5) / 2 * k ≤ (n : ℝ)
  · rw [exact_value hk hn]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  apply le_trans _ (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  obtain ⟨hp, hle, he, hi⟩ := parameters
  have hn0 := NeZero.pos n
  have ha : alpha ≤ (k : ℝ) / n := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge hn) hp.le,
      congrArg (· * (k : ℝ)) hi]
  apply (Paper.guarantee_iff (by linarith [Real.sqrt_nonneg 5])).mp
  rw [show 2 + Real.sqrt 5 = 2 / alpha - 1 by
    rw [eq_sub_iff_add_eq, eq_div_iff hp.ne']
    linarith only [hi]]
  exact quota hp ha he.le hle

/-- A cutoff N is the last possible exception, so the equality starts at N+1. -/
def Valid (k N : ℕ) :=
  ∀ n : ℕ, ∀ [NeZero n], N < n →
    Paper.W k n = ENNReal.ofReal (2 * n / (k : ℝ) - 1)

theorem valid_iff (hk : 2 ≤ k) {N : ℕ} :
    Valid k N ↔ (3 + Real.sqrt 5) / 2 * k ≤ (N : ℝ) + 1 := by
  refine ⟨Barrier.cutoff hk, fun h n _ hn => exact_value (by omega) (h.trans ?_)⟩
  exact_mod_cast (show N + 1 ≤ n by omega)

theorem least_cutoff (hk : 2 ≤ k) :
    IsLeast {N : ℕ | Valid k N} (⌈(3 + Real.sqrt 5) / 2 * k⌉₊ - 1) := by
  have h (N : ℕ) : Valid k N ↔ ⌈(3 + Real.sqrt 5) / 2 * k⌉₊ - 1 ≤ N := by
    rw [valid_iff hk, Nat.sub_le_iff_le_add, Nat.ceil_le]
    push_cast
    rfl
  exact ⟨(h _).mpr le_rfl, fun N hN => (h N).mp hN⟩


/-- Two opposite orders already force distortion at least three. -/
lemma opposite [NeZero n] (hn : 2 ≤ n) (hkn : k ≤ n) {D : ℝ}
    (h : Guarantee k n D) : 3 ≤ D := by
  let r (i : Bool) : Fin k ↪ Fin n :=
    if i then (Fin.castLEEmb hkn).trans Fin.revPerm.toEmbedding else Fin.castLEEmb hkn
  obtain ⟨w, hw⟩ := h Bool r
  let u (c : Fin n) : ℝ := if c = 0 then 0 else 2
  let v (i : Bool) : ℝ := (if w = 0 then 1 else 0) + if i then 1 else 0
  have hc : Consistent r v u := by
    intro i j c hle
    have hjk := j.isLt
    cases i
    · by_cases hj : r false j = 0
      · rw [hj]
        by_cases hw : w = 0 <;> by_cases he : c = 0 <;> norm_num [v, u, hw, he, Real.dist_eq]
      have he : c ≠ 0 := by
        intro e
        let z : Fin k := ⟨0, by omega⟩
        have h := hle z (by rw [e]; rfl)
        have hz : j = z := Fin.ext (Nat.eq_zero_of_le_zero h)
        exact hj (by rw [hz]; rfl)
      simp [u, hj, he]
    · by_cases hj : r true j = 0
      · have hj' : n - (j.val + 1) = 0 := congrArg Fin.val hj
        have h₀ : r true j = c := by
          have hpos : k = n := by omega
          let l : Fin k := ⟨c.rev.val, by rw [hpos]; exact c.rev.isLt⟩
          have hl : Fin.castLE hkn l = c.rev := Fin.ext rfl
          have h : r true l = c := by
            change (Fin.castLE hkn l).rev = c
            rw [hl, Fin.rev_rev]
          have hle' := hle l h
          have he : j = l := Fin.ext (by omega)
          rw [he, h]
        rw [h₀]
      by_cases hw : w = 0 <;> by_cases he : c = 0 <;> norm_num [v, u, hw, he, hj, Real.dist_eq]
  by_cases he : w = 0
  · let b : Fin n := ⟨1, by omega⟩
    have hb : b ≠ 0 := by intro e; have : 1 = 0 := congrArg Fin.val e; omega
    have hh := hw ℝ v u hc b
    norm_num [cost, Fintype.sum_bool, v, u, he, hb, Real.dist_eq] at hh
    linarith
  · have hh := hw ℝ v u hc 0
    norm_num [cost, Fintype.sum_bool, v, u, he, Real.dist_eq] at hh
    linarith

theorem strict [NeZero n] (hk : 2 ≤ k) (hkn : k ≤ n)
    (hn : (n : ℝ) < (3 + Real.sqrt 5) / 2 * k) :
    ENNReal.ofReal (2 * n / (k : ℝ) - 1) < Paper.W k n := by
  by_cases h : k + 2 ≤ n
  · exact Barrier.strict hk h hn
  have h₀ : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have h₂ : (n : ℝ) ≤ k + 1 := by exact_mod_cast (show n ≤ k + 1 by omega)
  have hd : 1 ≤ 2 * n / (k : ℝ) - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    linarith
  apply lt_of_not_ge
  rw [← Paper.guarantee_iff hd]
  intro hg
  have hh := opposite (hk.trans hkn) hkn hg
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)] at hh
  linarith

theorem exact_iff [NeZero n] (hk : 2 ≤ k) (hkn : k ≤ n) :
    Paper.W k n = ENNReal.ofReal (2 * n / (k : ℝ) - 1) ↔
      (3 + Real.sqrt 5) / 2 * k ≤ (n : ℝ) :=
  ⟨fun h => le_of_not_gt fun hn => (strict hk hkn hn).ne h.symm, exact_value (by omega)⟩


/-- One candidate gives ratio one, including the all-zero placement. -/
lemma singleton : Paper.W 1 1 = 1 := by
  apply le_antisymm
  · rw [← ENNReal.ofReal_one, ← Paper.guarantee_iff le_rfl]
    intro V inst ne r
    refine ⟨0, ?_⟩
    intro Y instY v u hc o
    rw [Subsingleton.elim o (0 : Fin 1), one_mul]
  · rw [Paper.minimax]
    let σ : Paper.Profile 1 1 := { voters := Unit, report := fun _ => Function.Embedding.refl _ }
    apply le_iSup_of_le σ
    apply le_iInf
    intro w
    unfold Paper.distortion
    let v : σ.voters → ℝ := fun _ => 0
    let u : Fin 1 → ℝ := fun _ => 0
    have hc : Consistent σ.report v u := fun _ _ _ _ => le_rfl
    apply le_iSup_of_le ℝ
    apply le_iSup_of_le (inferInstance : PseudoMetricSpace ℝ)
    apply le_iSup_of_le v
    apply le_iSup_of_le u
    apply le_iSup_of_le hc
    simp [Paper.ratio, Paper.best, Paper.avg, cost, v, u]

/-- For plurality ballots every positive n works. -/
theorem plurality : Valid 1 0 := by
  intro n inst hn
  by_cases he : n = 1
  · subst n
    norm_num [singleton]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hav : (1 : ℝ) / n ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  apply Paper.exact_of_least
  · push_cast
    linarith
  refine ⟨?_, fun _ h => lower (by decide) (by omega) h⟩
  rw [← div_div_eq_mul_div]
  intro V instV ne r
  obtain ⟨s, hs, w, hw, _⟩ := depth r (a := (1 : ℕ) / (n : ℝ)) (by positivity) le_rfl
  have hs₀ : s = 0 := by omega
  subst s
  refine ⟨w, ?_⟩
  intro Y instY v u hc o
  apply two_sets (Q := top r 0) _ (fun _ _ => bridge hc hs) (by positivity)
    (by push_cast; linarith) hw
  · have h : votes (top r 0) o = 0 := by simp [votes, hit, top]
    rw [h, sub_zero]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    push_cast
    linarith
  · intro i hi _
    have h := (mem_top hs i w).mp hi
    exact sub_nonpos.mpr (ranked hc (h.trans_le hs) (by omega))

end TopKVoting.Golden
