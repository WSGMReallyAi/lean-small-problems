module

public import LeanSmallProblems.TopKVoting.Biased

/-!
# Ordered ballots with exactly three omissions

Formalization of the two-level omission argument proposed in the review of
the seven-page draft. All quantities in Forest are normalized by voter count.
The link to arbitrary profiles is proved at the end of the file.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Twelve

def quota : ℝ := 500 / 1119
def f (x : ℝ) : ℝ := (619 * x - 119) / 500

theorem quota_add : quota + f quota = 762 / 1000 := by norm_num [quota, f]

/-- A hypothetical profile failing both polar tests. Above the quota choose
one failed test per candidate. The map nextC is ignored below the quota.
z w c is the proportion of ballots omitting both w and c. -/
structure Forest (n : ℕ) where
  p : Fin n → ℝ
  t : Fin n → ℝ
  z : Fin n → Fin n → ℝ
  nextC : Fin n → Fin n
  p0 : ∀ w, 0 ≤ p w
  pt : ∀ w, p w ≤ t w
  p1 : ∀ w, p w ≤ 1
  mass : ∑ w, p w = 1
  total : ∑ w, t w = (n : ℝ) - 3
  z0 : ∀ w c, 0 ≤ z w c
  symm : ∀ w c, z w c = z c w
  capacity : ∀ c, ∑ w ∈ univ.erase c, z w c = 2 * (1 - t c)
  fail : ∀ w, quota ≤ t w →
    p w < f (p (nextC w)) ∧ t w < t (nextC w) + f (p (nextC w)) ∧
    1 - t (nextC w) - f (p (nextC w)) < z w (nextC w)

namespace Forest
variable {n : ℕ} (g : Forest n)

def roots := univ.filter fun w => g.t w < quota
def preds (c : Fin n) := univ.filter fun w => quota ≤ g.t w ∧ g.nextC w = c
def middle := univ.filter fun c => quota ≤ g.t c ∧ (g.preds c).Nonempty

@[simp] lemma root {c} : c ∈ g.roots ↔ g.t c < quota := by simp [roots]
@[simp] lemma pred {w c} : w ∈ g.preds c ↔ quota ≤ g.t w ∧ g.nextC w = c := by
  simp [preds]
@[simp] lemma mid {c} : c ∈ g.middle ↔ quota ≤ g.t c ∧ (g.preds c).Nonempty := by
  simp [middle]

lemma edge {w c} (h : w ∈ g.preds c) :
    g.p w < g.p c ∧ g.p w < f (g.p c) ∧ g.t w < g.t c + f (g.p c) ∧
    1 - g.t c - f (g.p c) < g.z w c := by
  obtain ⟨hw, rfl⟩ := (g.pred).mp h
  have hs := g.fail w hw
  refine ⟨?_, hs⟩
  have hh := hs.1
  unfold f at hh
  linarith [g.p1 (g.nextC w)]

lemma out {c} (h : quota ≤ g.t c) : c ∈ g.preds (g.nextC c) :=
  g.pred.mpr ⟨h, rfl⟩

variable [NeZero n]

lemma max_root : ∃ a ∈ g.roots, ∀ w, g.p w ≤ g.p a := by
  obtain ⟨a, _, ha⟩ := exists_max_image univ g.p univ_nonempty
  refine ⟨a, g.root.mpr (lt_of_not_ge fun he => ?_), fun w => ha w (mem_univ _)⟩
  exact (g.edge (g.out he)).1.not_ge (ha _ (mem_univ _))

lemma first_cap (w : Fin n) : g.p w < quota := by
  obtain ⟨a, ha, h⟩ := g.max_root
  exact lt_of_le_of_lt ((h w).trans (g.pt a)) (g.root.mp ha)

lemma middle_bounds {c} (hc : c ∈ g.middle) :
    g.nextC c ∈ g.roots ∧ 192 / 1000 < g.p c ∧
    g.t c < 762 / 1000 ∧ f (g.p c) < 1525 / 10000 ∧
    347 / 1000 < g.p (g.nextC c) := by
  obtain ⟨h, w, hw⟩ := g.mid.mp hc
  have he := (g.edge hw).2.1
  have ⟨_, hp, ht, _⟩ := g.edge (g.out h)
  have hd := g.first_cap (g.nextC c)
  have hstop : g.t (g.nextC c) < quota := by
    by_contra! hmore
    have he' := (g.edge (g.out hmore)).2.1
    have he'' := g.first_cap (g.nextC (g.nextC c))
    unfold f at he hp he'
    unfold quota at he''
    linarith only [he, hp, he', he'', g.p0 w]
  refine ⟨g.root.mpr hstop, ?_, ?_, ?_, ?_⟩ <;>
    unfold f at * <;> unfold quota at * <;> linarith [g.p0 w]

omit [NeZero n] in
lemma incoming (c : Fin n) :
    (g.preds c).card * (1 - g.t c - f (g.p c)) ≤ ∑ w ∈ g.preds c, g.z w c := by
  have h := sum_le_sum (s := g.preds c) fun w hw => (g.edge hw).2.2.2.le
  simpa only [sum_const, nsmul_eq_mul] using h

omit [NeZero n] in
lemma subset_erase (c : Fin n) : g.preds c ⊆ univ.erase c := by
  intro w hw
  exact mem_erase.mpr ⟨fun e => (g.edge hw).1.ne (congrArg g.p e), mem_univ _⟩

/-- Reserve the successor's joint omissions before counting predecessors. -/
theorem middle_indegree {c} (hc : c ∈ g.middle) : (g.preds c).card ≤ 2 := by
  obtain ⟨hd, _, ht, hf, _⟩ := g.middle_bounds hc
  let d := g.nextC c
  have he : c ∈ g.preds d := g.out (g.mid.mp hc).1
  have hdc : d ∈ univ.erase c := mem_erase.mpr ⟨fun e =>
    (g.edge he).1.ne (congrArg g.p e.symm), mem_univ _⟩
  have hsub : g.preds c ⊆ (univ.erase c).erase d := by
    intro w hw
    refine mem_erase.mpr ⟨?_, g.subset_erase c hw⟩
    rintro rfl
    exact (g.root.mp hd).not_ge (g.pred.mp hw).1
  have hs := sum_le_sum_of_subset_of_nonneg (f := fun w => g.z w c) hsub
    (fun w _ _ => g.z0 w c)
  have hsum := add_sum_erase _ (fun w => g.z w c) hdc
  rw [g.capacity, g.symm d c] at hsum
  have hz : 238 / 1000 < g.z c d := by
    have h₁ := (g.edge he).2.2.2
    have h₂ : g.t d < quota := g.root.mp hd
    have h₃ := g.first_cap d
    unfold f at h₁
    unfold quota at h₂ h₃
    linarith
  by_contra! h
  have h3 : (3 : ℝ) ≤ (g.preds c).card := by exact_mod_cast (show 3 ≤ _ by omega)
  have hpos : 0 ≤ 1 - g.t c - f (g.p c) := by linarith
  linarith only [ht, hf, hz, hsum, (g.incoming c).trans hs,
    mul_le_mul_of_nonneg_right h3 hpos]

theorem root_indegree {c} (hc : c ∈ g.roots) : (g.preds c).card ≤ 4 := by
  have hs := sum_le_sum_of_subset_of_nonneg (f := fun w => g.z w c) (g.subset_erase c)
    (fun w _ _ => g.z0 w c)
  rw [g.capacity] at hs
  have ht := g.root.mp hc
  have hp := g.first_cap c
  unfold quota at ht hp
  have hf : f (g.p c) < 3154 / 10000 := by unfold f; linarith
  by_contra! h
  have h5 : (5 : ℝ) ≤ (g.preds c).card := by exact_mod_cast (show 5 ≤ _ by omega)
  have hpos : 0 ≤ 1 - g.t c - f (g.p c) := by linarith
  linarith only [ht, hf, (g.incoming c).trans hs, mul_le_mul_of_nonneg_right h5 hpos]

omit [NeZero n] in
lemma middle_mass {a} (ha : a ∈ g.roots) : (∑ c ∈ g.middle, g.p c) ≤ 1 - g.p a := by
  have hsub : g.middle ⊆ univ.erase a := by
    intro c hc
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    rintro rfl
    exact (g.root.mp ha).not_ge (g.mid.mp hc).1
  have h := sum_le_sum_of_subset_of_nonneg (f := g.p) hsub (fun w _ _ => g.p0 w)
  have h' := add_sum_erase _ g.p (mem_univ a)
  rw [g.mass] at h'
  linarith

theorem middle_count : g.middle.card ≤ 3 := by
  by_contra! h
  obtain ⟨c, hc⟩ := card_pos.mp (show 0 < g.middle.card by omega)
  obtain ⟨hd, _, _, _, hp⟩ := g.middle_bounds hc
  have hs := sum_le_sum (s := g.middle) fun i hi => (g.middle_bounds hi).2.1.le
  rw [sum_const, nsmul_eq_mul] at hs
  have h4 : (4 : ℝ) ≤ g.middle.card := by exact_mod_cast (show 4 ≤ _ by omega)
  linarith only [g.middle_mass hd, hs, hp, h4]

theorem two_roots (hn : 12 ≤ n) : 2 ≤ g.roots.card := by
  by_contra! h
  obtain ⟨a, ha, _⟩ := g.max_root
  have hu := card_le_one.mp (show g.roots.card ≤ 1 by omega)
  have cover : univ ⊆ g.roots ∪ g.preds a ∪ g.middle.biUnion g.preds := by
    intro w _
    by_cases hw : g.t w < quota
    · exact mem_union_left _ (mem_union_left _ (g.root.mpr hw))
    have he := g.out (not_lt.mp hw)
    by_cases hd : g.t (g.nextC w) < quota
    · have eq := hu _ (g.root.mpr hd) a ha
      rw [eq] at he
      exact mem_union_left _ (mem_union_right _ he)
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨_, g.mid.mpr ⟨not_lt.mp hd, w, he⟩, he⟩)
  have h1 := card_le_card cover
  rw [card_univ, Fintype.card_fin] at h1
  have h2 := card_union_le g.roots (g.preds a)
  have h3 := card_union_le (g.roots ∪ g.preds a) (g.middle.biUnion g.preds)
  have h4 := (card_biUnion_le (s := g.middle) (t := g.preds)).trans
    (sum_le_sum fun _ hc => g.middle_indegree hc)
  simp only [sum_const, smul_eq_mul] at h4
  have := g.middle_count
  have := g.root_indegree ha
  omega

omit [NeZero n] in
lemma positive {c} (hc : c ∈ g.middle) : 0 < f (g.p c) := by
  obtain ⟨w, hw⟩ := (g.mid.mp hc).2
  exact (g.p0 w).trans_lt (g.edge hw).2.1

/-- Inequality (D). The explicit bound B ≥ quota also covers the
case of an empty middle layer, for which B = 0.762 suffices. -/
theorem coverage (hn : 12 ≤ n) (B : ℝ) (hB : quota ≤ B)
    (hmax : ∀ d, quota + f (g.p d) ≤ B) :
    (n : ℝ) - 3 < 2 * quota + (n - 2 : ℝ) * B + 2 * ∑ c ∈ g.middle, f (g.p c) := by
  let inc (w c : Fin n) := if w ∈ g.preds c then f (g.p c) else 0
  have h0 (w c) (hc : c ∈ g.middle) : 0 ≤ inc w c := by
    unfold inc
    split
    · exact (g.positive hc).le
    · exact le_rfl
  have point (w) :
      g.t w < B + (if w ∈ g.roots then quota - B else 0) + ∑ c ∈ g.middle, inc w c := by
    have hs := sum_nonneg (s := g.middle) (h0 w)
    by_cases hw : w ∈ g.roots
    · rw [ite_eq_left hw]
      linarith [g.root.mp hw]
    rw [ite_eq_right hw, add_zero]
    have he := g.out (le_of_not_gt fun h => hw (g.root.mpr h))
    have ht := (g.edge he).2.2.1
    by_cases hd : g.t (g.nextC w) < quota
    · linarith [hmax (g.nextC w)]
    have hm := g.mid.mpr ⟨not_lt.mp hd, w, he⟩
    have hstop := g.root.mp (g.middle_bounds hm).1
    have hbound := (g.edge (g.out (g.mid.mp hm).1)).2.2.1
    have hadd := single_le_sum (f := inc w) (h0 w) hm
    rw [show inc w (g.nextC w) = f (g.p (g.nextC w)) by simp only [inc, ite_eq_left he]] at hadd
    linarith only [ht, hadd, hstop, hbound, hmax (g.nextC (g.nextC w))]
  have each (c) (hc : c ∈ g.middle) : (∑ w, inc w c) ≤ 2 * f (g.p c) := by
    unfold inc
    rw [← sum_filter, show univ.filter (· ∈ g.preds c) = g.preds c by ext; simp,
      sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (g.positive hc).le
    exact_mod_cast g.middle_indegree hc
  have hs := sum_lt_sum_of_nonempty univ_nonempty fun w _ => point w
  rw [g.total, sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← sum_filter, show univ.filter (· ∈ g.roots) = g.roots by ext; simp,
      sum_const, nsmul_eq_mul, sum_comm] at hs
  have hi := sum_le_sum each
  rw [← mul_sum] at hi
  have hr : (2 : ℝ) ≤ g.roots.card := by exact_mod_cast g.two_roots hn
  linarith only [hs, hi, mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hB)]

include g in
theorem impossible (hn : 12 ≤ n) : False := by
  have hn' : (12 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases small : g.middle.card ≤ 1
  · have hs := sum_le_sum (s := g.middle) fun _ hc => (g.middle_bounds hc).2.2.2.1.le
    rw [sum_const, nsmul_eq_mul] at hs
    have h1 : (g.middle.card : ℝ) ≤ 1 := by exact_mod_cast small
    have hB (d) : quota + f (g.p d) ≤ 762 / 1000 := by
      rw [← quota_add]
      unfold f
      linarith [g.first_cap d]
    have h := g.coverage hn _ (by norm_num [quota] : quota ≤ 762 / 1000) hB
    unfold quota at h
    linarith
  obtain ⟨a, ha, hmax⟩ := g.max_root
  obtain ⟨c, hc⟩ := card_pos.mp (show 0 < g.middle.card by omega)
  have hB (d) : quota + f (g.p d) ≤ quota + f (g.p a) := by
    unfold f
    linarith [hmax d]
  have h := g.coverage hn _ ((le_add_of_nonneg_right (g.positive hc).le).trans (hB c)) hB
  have hsum : (∑ c ∈ g.middle, f (g.p c)) =
      (619 * (∑ c ∈ g.middle, g.p c) - 119 * g.middle.card) / 500 := by
    simp only [f, ← sum_div, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum] at h
  have h2 : (2 : ℝ) ≤ g.middle.card := by exact_mod_cast (show 2 ≤ _ by omega)
  have hmul := mul_nonneg (show (0 : ℝ) ≤ n - 4 by linarith)
    (sub_nonneg.mpr (g.first_cap a).le)
  unfold f quota at h
  unfold quota at hmul
  linarith only [h, h2, hmul, g.middle_mass ha, hn']

end Forest

open Paper Linear Polar
variable {V : Type} [Fintype V] {k n : ℕ}

/-- Joint omission count before dividing by electorate size. -/
def missed (r : V → Fin k ↪ Fin n) (w c : Fin n) :=
  ∑ i, (1 - hit (listed r) w i) * (1 - hit (listed r) c i)

lemma joint_lower (r : V → Fin k ↪ Fin n) (w c : Fin n) :
    (Fintype.card V : ℝ) - votes (listed r) c - ahead r w c ≤ missed r w c := by
  classical
  have h (i : V) : 1 - hit (listed r) c i - (if Above (r i) w c then (1 : ℝ) else 0) ≤
      (1 - hit (listed r) w i) * (1 - hit (listed r) c i) := by
    by_cases hi : w ∈ listed r i ∧ c ∉ listed r i
    · obtain ⟨j, _, hj⟩ := mem_map.mp hi.1
      have he : Above (r i) w c := hj ▸ above_of_missing j hi.2
      simp [hit, hi.1, hi.2, he]
    · unfold hit
      split_ifs <;> norm_num
      tauto
  have hs := sum_le_sum (s := univ) fun i _ => h i
  simpa only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
    votes, ahead, missed] using hs

lemma joint_total (r : V → Fin k ↪ Fin n) (h : k + 3 = n) (c : Fin n) :
    ∑ w ∈ univ.erase c, missed r w c =
      2 * ((Fintype.card V : ℝ) - votes (listed r) c) := by
  have h1 (i : V) : ∑ w, (1 - hit (listed r) w i) = 3 := by
    have hk : (k : ℝ) + 3 = n := by exact_mod_cast h
    simp [hit, sum_sub_distrib, show (listed r i).card = k by simp [listed]]
    linarith
  have hall : ∑ w, missed r w c = 3 * ((Fintype.card V : ℝ) - votes (listed r) c) := by
    unfold missed
    rw [sum_comm]
    simp only [← sum_mul, h1, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
      nsmul_eq_mul, mul_one, votes]
  have diag : missed r c c = (Fintype.card V : ℝ) - votes (listed r) c := by
    have he (i : V) : (1 - hit (listed r) c i) * (1 - hit (listed r) c i) =
        1 - hit (listed r) c i := by unfold hit; split <;> norm_num
    simp only [missed, he, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, votes]
  have hs := add_sum_erase _ (fun w => missed r w c) (mem_univ c)
  linarith

/-- Construct the normalized graph from a failed polar guarantee on one profile. -/
lemma of_bad [Nonempty V] (r : V → Fin k ↪ Fin n) (hk : 0 < k) (h : k + 3 = n)
    (bad : ∀ w, 500 * (Fintype.card V : ℝ) ≤ 1119 * votes (listed r) w →
      ∃ c, w ≠ c ∧ 619 * ((Fintype.card V : ℝ) - firsts (first r hk) c) <
        500 * ((Fintype.card V : ℝ) - ahead r w c)) : Nonempty (Forest n) := by
  classical
  let N : ℝ := Fintype.card V
  have hp : 0 < N := by unfold N; positivity
  let P := firsts (first r hk)
  let T := votes (listed r)
  have choice (w) : ∃ c, quota ≤ T w / N →
      w ≠ c ∧ 619 * (N - P c) < 500 * (N - ahead r w c) := by
    by_cases hw : quota ≤ T w / N
    · obtain ⟨c, hc⟩ := bad w (by
        rw [le_div_iff₀ hp, quota] at hw
        change 500 * N ≤ 1119 * T w
        linarith)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨w, fun hh => (hw hh).elim⟩
  choose b hb using choice
  refine ⟨⟨fun w => P w / N, fun w => T w / N, fun w c => missed r w c / N, b,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro w
    unfold P firsts
    positivity
  · intro w
    apply div_le_div_of_nonneg_right _ hp.le
    apply sum_le_sum
    intro i _
    by_cases hi : first r hk i = w
    · have he : w ∈ listed r i := mem_map.mpr ⟨_, mem_univ _, hi⟩
      simp [hi, hit, he]
    · rw [ite_eq_right hi, hit]
      split <;> norm_num
  · intro w
    rw [div_le_iff₀ hp, one_mul]
    have h1 : P w ≤ ∑ _ : V, (1 : ℝ) := by
      apply sum_le_sum
      intro i _
      split <;> norm_num
    simpa [N] using h1
  · rw [← sum_div, div_eq_iff hp.ne', one_mul]
    unfold P firsts
    rw [sum_comm]
    simp [N]
  · have ht : ∑ w, T w = N * k := count (listed r) (by simp [listed])
    have he : (k : ℝ) + 3 = n := by exact_mod_cast h
    rw [← sum_div, ht, div_eq_iff hp.ne', ← he]
    ring
  · intro w c
    apply div_nonneg _ hp.le
    apply sum_nonneg
    intro i _
    unfold hit
    split_ifs <;> norm_num
  · intro w c
    unfold missed
    simp only [mul_comm]
  · intro c
    rw [← sum_div, joint_total r h, div_eq_iff hp.ne']
    change 2 * (N - T c) = 2 * (1 - T c / N) * N
    field_simp
  · intro w hw
    obtain ⟨hne, he⟩ := hb w hw
    have hm : P w ≤ ahead r w (b w) ∧ T w ≤ T (b w) + ahead r w (b w) :=
      margins r hk hne
    have hz : N - T (b w) - ahead r w (b w) ≤ missed r w (b w) := joint_lower r _ _
    simp only [f]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> linarith only [hm.1, hm.2, hz, he]

end TopKVoting.Twelve

namespace TopKVoting.Polar
open Paper Linear Twelve
variable {k n : ℕ} [NeZero n]

theorem upper_three_omissions (hn : 12 ≤ n) (hkn : k + 3 = n) :
    W k n ≤ ENNReal.ofReal bound := by
  have hk : 0 < k := by omega
  apply iSup_le
  intro σ
  by_contra! h
  have bad (w : Fin n) (hw : 500 * (Fintype.card σ.voters : ℝ) ≤
      1119 * votes (listed σ.report) w) :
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
      · subst c; exact approval_exact σ (by omega) w hw
      · exact core σ e
  obtain ⟨g⟩ := of_bad σ.report hk hkn bad
  exact g.impossible hn

end TopKVoting.Polar

namespace TopKVoting.Biased
variable {k n : ℕ} [NeZero n]

theorem bounds_three_omissions (hn : 12 ≤ n) (hkn : k + 3 = n) :
    polarW k n ≤ ENNReal.ofReal (869 / 250) ∧
    ENNReal.ofReal (869 / 250) < ENNReal.ofReal (963 / 277) ∧
    ENNReal.ofReal (963 / 277) ≤ W k n ∧
    ENNReal.ofReal (963 / 277) ≤ Paper.W k n := by
  rw [polar_eq]
  refine ⟨Polar.upper_three_omissions hn hkn, ?_, quantitative (by omega) hkn.le,
    Nonpolar.quantitative (by omega) hkn.le⟩
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 963 / 277)).mpr (by norm_num)

theorem separation_three_omissions (hn : 12 ≤ n) (hkn : k + 3 = n) :
    polarW k n < W k n := by
  obtain ⟨hu, hgap, hl, _⟩ := bounds_three_omissions hn hkn
  exact lt_of_le_of_lt hu (lt_of_lt_of_le hgap hl)

theorem counterexample12 : polarW 9 12 < W 9 12 :=
  separation_three_omissions (by norm_num) rfl

end TopKVoting.Biased
