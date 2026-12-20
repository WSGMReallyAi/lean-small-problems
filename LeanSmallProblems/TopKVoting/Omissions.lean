module

public import LeanSmallProblems.TopKVoting.Twelve

/-!
# Polar distortion with an arbitrary number of omissions

For bounds near 3.474, combine total omissions and joint omissions with a
distinguished root. Decimals in this file are exact real rationals.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Omissions

def f (p : ℝ) : ℝ := 1.2365 * p - 0.2365

structure Graph (n : ℕ) (s r b : ℝ) where
  p : Fin n → ℝ
  t : Fin n → ℝ
  z : Fin n → Fin n → ℝ
  nextC : Fin n → Fin n
  r0 : 0.4468 ≤ r
  r1 : r ≤ 0.4472
  b0 : 0.762 ≤ b
  p0 : ∀ w, 0 ≤ p w
  pt : ∀ w, p w ≤ t w
  t1 : ∀ w, t w ≤ 1
  mass : ∑ w, p w = 1
  total : ∑ w, t w = (n : ℝ) - s
  z0 : ∀ w c, 0 ≤ z w c
  symm : ∀ w c, z w c = z c w
  capacity : ∀ c, ∑ w ∈ univ.erase c, z w c = (s - 1) * (1 - t c)
  fail : ∀ w, r ≤ t w →
    p w < f (p (nextC w)) ∧ t w < t (nextC w) + f (p (nextC w)) ∧
    1 - t (nextC w) - f (p (nextC w)) < z w (nextC w) ∧
    t w < t (nextC w) + b - r ∧
    ∀ d, z (nextC w) d - f (p (nextC w)) < z w d

namespace Graph
variable {n : ℕ} {s r b : ℝ} (g : Graph n s r b)

def roots := univ.filter fun w => g.t w < r
def preds (c : Fin n) := univ.filter fun w => r ≤ g.t w ∧ g.nextC w = c
def middle := univ.filter fun c => r ≤ g.t c ∧ (g.preds c).Nonempty

@[simp] lemma root {c} : c ∈ g.roots ↔ g.t c < r := by simp [roots]
@[simp] lemma pred {w c} : w ∈ g.preds c ↔ r ≤ g.t w ∧ g.nextC w = c := by
  simp [preds]
@[simp] lemma mid {c} : c ∈ g.middle ↔ r ≤ g.t c ∧ (g.preds c).Nonempty := by
  simp [middle]

lemma edge {w c} (h : w ∈ g.preds c) :
    g.p w < g.p c ∧ g.p w < f (g.p c) ∧ g.t w < g.t c + f (g.p c) ∧
    1 - g.t c - f (g.p c) < g.z w c ∧
    g.t w < g.t c + b - r ∧ ∀ d, g.z c d - f (g.p c) < g.z w d := by
  obtain ⟨hw, rfl⟩ := (g.pred).mp h
  have hs := g.fail w hw
  refine ⟨?_, hs⟩
  have hh := hs.1
  unfold f at hh
  linarith [g.pt (g.nextC w), g.t1 (g.nextC w)]

lemma out {c} (h : r ≤ g.t c) : c ∈ g.preds (g.nextC c) :=
  g.pred.mpr ⟨h, rfl⟩

variable [NeZero n]

lemma max_root : ∃ a ∈ g.roots, ∀ w, g.p w ≤ g.p a := by
  obtain ⟨a, _, ha⟩ := exists_max_image univ g.p univ_nonempty
  refine ⟨a, g.root.mpr (lt_of_not_ge fun he => ?_), fun w => ha w (mem_univ _)⟩
  exact (g.edge (g.out he)).1.not_ge (ha _ (mem_univ _))

lemma first_cap (w : Fin n) : g.p w < r := by
  obtain ⟨a, ha, h⟩ := g.max_root
  exact lt_of_le_of_lt ((h w).trans (g.pt a)) (g.root.mp ha)

lemma middle_bounds {c} (hc : c ∈ g.middle) :
    g.nextC c ∈ g.roots ∧ 0.191 < g.p c ∧
    g.t c < 0.7637 ∧ f (g.p c) < 0.1549 ∧
    0.345 < g.p (g.nextC c) := by
  obtain ⟨h, w, hw⟩ := g.mid.mp hc
  have he := (g.edge hw).2.1
  have ⟨_, hp, ht, _⟩ := g.edge (g.out h)
  have hd := g.first_cap (g.nextC c)
  have hstop : g.t (g.nextC c) < r := by
    by_contra! hmore
    have he' := (g.edge (g.out hmore)).2.1
    have he'' := g.first_cap (g.nextC (g.nextC c))
    unfold f at he hp he'
    linarith only [he, hp, he', he'', g.p0 w, g.r1]
  refine ⟨g.root.mpr hstop, ?_, ?_, ?_, ?_⟩ <;>
    unfold f at * <;> linarith [g.p0 w, g.r1]

omit [NeZero n] in
lemma incoming (c : Fin n) :
    (g.preds c).card * (1 - g.t c - f (g.p c)) ≤ ∑ w ∈ g.preds c, g.z w c := by
  have h := sum_le_sum (s := g.preds c) fun w hw => (g.edge hw).2.2.2.1.le
  simpa only [sum_const, nsmul_eq_mul] using h

omit [NeZero n] in
lemma subset_erase (c : Fin n) : g.preds c ⊆ univ.erase c := by
  intro w hw
  exact mem_erase.mpr ⟨fun e => (g.edge hw).1.ne (congrArg g.p e), mem_univ _⟩

/-- Reserve the successor's joint omissions before counting predecessors. -/
theorem middle_indegree (hs : s = 2 ∨ 3 ≤ s) {c} (hc : c ∈ g.middle) :
    ((g.preds c).card : ℝ) ≤ 2.91 * (s - 2) := by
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
  have hs' := sum_le_sum_of_subset_of_nonneg (f := fun w => g.z w c) hsub
    (fun w _ _ => g.z0 w c)
  have hsum := add_sum_erase _ (fun w => g.z w c) hdc
  rw [g.capacity, g.symm d c] at hsum
  have hz : 0.2363 < g.z c d := by
    have h₁ := (g.edge he).2.2.2.1
    have h₂ : g.t d < r := g.root.mp hd
    have h₃ := g.first_cap d
    unfold f at h₁
    linarith [g.r1]
  let m : ℝ := (g.preds c).card
  have hi : m * (1 - g.t c - f (g.p c)) + 0.2363 < (s - 1) * (1 - g.t c) := by
    unfold m
    linarith only [(g.incoming c).trans hs', hz, hsum]
  change m ≤ _
  by_cases hm : m ≤ s - 1
  · have hm1 : 1 ≤ m := by unfold m; exact_mod_cast (g.mid.mp hc).2.card_pos
    rcases hs with hs | hs
    · subst s; have hm2 : m = 1 := by linarith
      rw [hm2] at hi; linarith
    · linarith
  have hmul := mul_nonneg (sub_nonneg.mpr (not_le.mp hm).le) (sub_nonneg.mpr ht.le)
  have hm0 : 0 ≤ m := by unfold m; positivity
  have hs2 : 2 ≤ s := by rcases hs with h | h <;> linarith
  linarith only [hi, hmul, mul_le_mul_of_nonneg_left hf.le hm0, hs2]

/-- Either there is only one root or a two-edge path with large combined
first-place share. The second case forces all middle vertices under one root. -/
def Focus (d : Fin n) : Prop :=
  ∀ x ∈ g.roots, x ≠ d → ∃ c ∈ g.middle, g.nextC c = d ∧ 0.637 < g.p d + g.p c

theorem focus_exists (ht : 2 * r + (n - 2 : ℝ) * b ≤ (n : ℝ) - s) :
    ∃ d ∈ g.roots, g.Focus d := by
  by_cases high : ∃ w, b ≤ g.t w
  · obtain ⟨w, hw⟩ := high
    have he := g.out (show r ≤ g.t w by linarith [g.r1, g.b0])
    have hm : g.nextC w ∈ g.middle := by
      refine g.mid.mpr ⟨?_, w, he⟩
      linarith [(g.edge he).2.2.2.2.1]
    have hd := (g.middle_bounds hm).1
    refine ⟨_, hd, fun _ _ _ => ⟨_, hm, rfl, ?_⟩⟩
    have h₁ := (g.edge he).2.2.1
    have h₂ := (g.edge (g.out (g.mid.mp hm).1)).2.2.1
    unfold f at h₁ h₂
    linarith [g.root.mp hd, g.r1, g.b0]
  obtain ⟨d, hd, _⟩ := g.max_root
  refine ⟨d, hd, fun x hx hne => False.elim ?_⟩
  have h (w) : g.t w < b + (if w = d then r - b else 0) + (if w = x then r - b else 0) := by
    by_cases e : w = d
    · subst w; simp [hne.symm, g.root.mp hd]
    by_cases e' : w = x
    · subst w; simp [hne, g.root.mp hx]
    simp [e, e', lt_of_not_ge (fun h => high ⟨w, h⟩)]
  have ha := sum_lt_sum_of_nonempty univ_nonempty fun w _ => h w
  simp [g.total, sum_add_distrib] at ha
  linarith

omit [NeZero n] in
lemma mass_bound {a : Fin n} (S : Finset (Fin n)) (ha : a ∉ S) :
    g.p a + ∑ c ∈ S, g.p c ≤ 1 := by
  rw [← sum_insert ha, ← g.mass]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => g.p0 i)

omit [NeZero n] in
lemma apart {x c} (hx : x ∈ g.roots) (hc : c ∈ g.middle) : x ≠ c := by
  rintro rfl
  exact (g.root.mp hx).not_ge (g.mid.mp hc).1

omit [NeZero n] in
lemma three {d x c} (hd : d ∈ g.roots) (hx : x ∈ g.roots) (hne : x ≠ d)
    (hc : c ∈ g.middle) : g.p d + g.p x + g.p c ≤ 1 := by
  have h := g.mass_bound (a := d) {x,c} (by simp [hne.symm, g.apart hd hc])
  rw [sum_pair (g.apart hx hc)] at h
  linarith

theorem common {d} (hd : d ∈ g.roots) (hf : g.Focus d) {c} (hc : c ∈ g.middle) :
    g.nextC c = d := by
  by_contra hn
  obtain ⟨x, _, _, _, hp⟩ := g.middle_bounds hc
  obtain ⟨i, hi, hi2, hh⟩ := hf _ x hn
  by_cases e : i = c
  · subst i
    exact hn hi2
  have h := g.mass_bound (a := d) {g.nextC c, i, c} (by
    simp [Ne.symm hn, g.apart hd hi, g.apart hd hc])
  simp [g.apart x hi, g.apart x hc, e] at h
  linarith [(g.middle_bounds hc).2.1]

def bonus (d c : Fin n) := max 0 (f (g.p d) + f (g.p c) - 0.3165)
def extra (d : Fin n) := ∑ c ∈ g.middle, g.bonus d c

omit [NeZero n] in
lemma extra_pos (d) : 0 ≤ g.extra d := sum_nonneg fun _ _ => le_max_left _ _

/-- Each positive bonus uses part of the same unit mass. -/
lemma budget {d} (hd : d ∈ g.roots) :
    g.extra d ≤ 0.211 ∧
    ∀ x ∈ g.roots, x ≠ d → g.extra d = 0 ∨ g.extra d + f (g.p x) ≤ 0.2105 := by
  let S := g.middle.filter fun c => 0 < g.bonus d c
  have hS {c} (hc : c ∈ S) := (mem_filter.mp hc).1
  have hsum : g.extra d = ∑ c ∈ S, g.bonus d c := by
    symm
    apply sum_subset (filter_subset _ _)
    intro c hc hn
    exact le_antisymm (not_lt.mp fun h => hn (mem_filter.mpr ⟨hc,h⟩)) (le_max_left _ _)
  by_cases h : S.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hsum
    exact ⟨by linarith, fun _ _ _ => Or.inl hsum⟩
  have he : g.extra d = (S.card : ℝ) * (f (g.p d) - 0.553) +
      1.2365 * ∑ c ∈ S, g.p c := by
    rw [hsum, ← nsmul_eq_mul, ← sum_const, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro c hc
    have hp := (mem_filter.mp hc).2
    unfold bonus at hp ⊢
    rw [max_eq_right (by exact (lt_of_not_ge fun h => (not_lt.mpr (max_le le_rfl h)) hp).le)]
    unfold f
    ring
  have hpd := g.first_cap d
  have hn (x) (hx : x ∈ g.roots) : x ∉ S := fun hc => g.apart hx (hS hc) rfl
  have hneg : f (g.p d) - 0.553 ≤ 0 := by unfold f; linarith [g.r1]
  constructor
  · by_cases hs : S.card = 1
    · obtain ⟨c, hc⟩ := card_eq_one.mp hs
      have hm := hS (show c ∈ S by simp [hc])
      rw [hc, sum_singleton] at hsum
      rw [hsum, bonus]
      have hb := (g.middle_bounds hm).2.2.2.1
      exact max_le (by norm_num) (by unfold f at *; linarith [g.r1])
    have h2 : (2 : ℝ) ≤ S.card := by exact_mod_cast (show 2 ≤ S.card by have := h.card_pos; omega)
    have hl := mul_le_mul_of_nonpos_right h2 hneg
    have hu := g.mass_bound _ (hn d hd)
    unfold f at hl he
    linarith [g.r1]
  · intro x hx hne
    right
    have h1 : (1 : ℝ) ≤ S.card := by exact_mod_cast h.card_pos
    have hl := mul_le_mul_of_nonpos_right h1 hneg
    have hu := g.mass_bound (a := d) (insert x S) (by simp [hne.symm, hn d hd])
    rw [sum_insert (hn x hx)] at hu
    unfold f at hl he ⊢
    linarith

def weight (d : Fin n) := 0.3 + 1.25 * g.extra d
def joint (d w : Fin n) := g.z w d * 0.5528 / (1 - g.t d)
def charge (d w : Fin n) :=
  (1 - g.weight d) * (1 - g.t w) + g.weight d * g.joint d w

lemma weights {d} (hd : d ∈ g.roots) :
    0 ≤ g.weight d ∧ g.weight d ≤ 1 ∧
    0.2363 ≤ (1 - g.weight d) * (0.34 + g.extra d) := by
  have h := (g.budget hd).1
  have h0 := g.extra_pos d
  unfold weight
  refine ⟨by linarith, by linarith, ?_⟩
  linarith only [h0, mul_nonneg h0 (sub_nonneg.mpr h)]

lemma outer {d w} (hd : d ∈ g.roots) (hf : g.Focus d) (_hne : w ≠ d)
    (h : w ∈ g.roots ∨ (g.nextC w ∈ g.roots ∧ g.nextC w ≠ d ∧ r ≤ g.t w)) :
    0.2363 ≤ g.charge d w := by
  have ht : 0.34 + g.extra d ≤ 1 - g.t w := by
    rcases h with h | ⟨hx, hn, hw⟩
    · linarith [(g.budget hd).1, g.root.mp h, g.r1]
    have h1 := (g.edge (g.out hw)).2.2.1
    have h2 := g.root.mp hx
    rcases (g.budget hd).2 _ hx hn with he | he
    · obtain ⟨c,hc,_,hp⟩ := hf _ hx hn
      unfold f at h1
      linarith [g.three hd hx hn hc, g.r1]
    · linarith [g.r1]
  obtain ⟨h0,h1,h2⟩ := g.weights hd
  have hj : 0 ≤ g.joint d w := div_nonneg
    (mul_nonneg (g.z0 _ _) (by norm_num)) (by linarith [g.root.mp hd, g.r1])
  exact h2.trans ((mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h1)).trans
    (le_add_of_nonneg_right (mul_nonneg h0 hj)))

lemma inner {d w} (hd : d ∈ g.roots) {a : ℝ} (ha : 0 ≤ a)
    (ht : g.t w < g.t d + a) (hz : 1 - g.t d - a < g.z w d) :
    0.5528 - a ≤ g.charge d w := by
  have h1 : 0.5528 ≤ 1 - g.t d := by linarith [g.root.mp hd, g.r1]
  have hj : 0.5528 - a ≤ g.joint d w := by
    rw [joint, le_div_iff₀ (by linarith : 0 < 1 - g.t d)]
    linarith only [hz, mul_le_mul_of_nonneg_left h1 ha]
  obtain ⟨h0,hw,_⟩ := g.weights hd
  unfold charge
  linarith only [mul_le_mul_of_nonneg_left hj h0, mul_le_mul_of_nonneg_left
    (show 0.5528 - a ≤ 1 - g.t w by linarith) (sub_nonneg.mpr hw)]

def inc (d w c : Fin n) := if w ∈ g.preds c then g.bonus d c else 0

omit [NeZero n] in
lemma inc_pos (d w c) : 0 ≤ g.inc d w c := by
  unfold inc
  split
  · exact le_max_left _ _
  · exact le_rfl

lemma point {d} (hd : d ∈ g.roots) (hf : g.Focus d) (w) (hw : w ≠ d) :
    0.2363 ≤ g.charge d w + ∑ c ∈ g.middle, g.inc d w c := by
  have h0 := sum_nonneg (s := g.middle) fun i _ => g.inc_pos d w i
  by_cases hr : g.t w < r
  · exact le_add_of_le_of_nonneg (g.outer hd hf hw (.inl (g.root.mpr hr))) h0
  have he := g.out (not_lt.mp hr)
  by_cases h : g.nextC w = d
  · rw [h] at he
    have ht := (g.edge he).2.2.1
    have hz := (g.edge he).2.2.2.1
    have hi := g.inner hd ((g.p0 w).trans (g.edge he).2.1.le) ht hz
    unfold f at hi
    linarith [g.first_cap d, g.r1]
  by_cases hc : g.t (g.nextC w) < r
  · exact le_add_of_le_of_nonneg (g.outer hd hf hw
      (.inr ⟨g.root.mpr hc, h, not_lt.mp hr⟩)) h0
  have hm := g.mid.mpr ⟨not_lt.mp hc, w, he⟩
  have hd' := g.out (not_lt.mp hc)
  rw [g.common hd hf hm] at hd'
  have hpos := add_nonneg ((g.p0 _).trans (g.edge hd').2.1.le)
    ((g.p0 _).trans (g.edge he).2.1.le)
  have hi := g.inner (w := w) hd hpos
    (by linarith [(g.edge he).2.2.1, (g.edge hd').2.2.1])
    (by linarith [(g.edge he).2.2.2.2.2 d, (g.edge hd').2.2.2.1])
  have hs := single_le_sum (f := g.inc d w) (fun c _ => g.inc_pos d w c) hm
  rw [show g.inc d w (g.nextC w) = g.bonus d (g.nextC w) by simp [inc, he]] at hs
  exact by linarith only [hi, (le_max_right _ _).trans (show
    max 0 (f (g.p d) + f (g.p (g.nextC w)) - 0.3165) ≤ _ from hs)]

theorem weighted (ht : 2 * r + (n - 2 : ℝ) * b ≤ (n : ℝ) - s)
    {m : ℝ} (hm : ∀ c ∈ g.middle, ((g.preds c).card : ℝ) ≤ m) :
    ∃ E : ℝ, 0 ≤ E ∧ E ≤ 0.211 ∧
      0.2363 * (n - 1 : ℝ) ≤ 0.86584 * s - 0.5528 + (m - 0.559 * s) * E := by
  obtain ⟨d,hd,hf⟩ := g.focus_exists ht
  refine ⟨_, g.extra_pos d, (g.budget hd).1, ?_⟩
  have hc : (∑ w ∈ univ.erase d, g.charge d w) ≤
      (1 - g.weight d) * (s - 0.5528) + g.weight d * ((s - 1) * 0.5528) := by
    have he := add_sum_erase univ (fun w => 1 - g.t w) (mem_univ d)
    conv_rhs at he =>
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, g.total]
    unfold charge joint
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div, ← sum_mul, g.capacity,
      show (s - 1) * (1 - g.t d) * 0.5528 / (1 - g.t d) = (s - 1) * 0.5528 by
        rw [div_eq_iff (by linarith [g.root.mp hd, g.r1] : 1 - g.t d ≠ 0)]; ring]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith [g.root.mp hd, g.r1])
      (sub_nonneg.mpr (g.weights hd).2.1)) le_rfl
  have hi : (∑ c ∈ g.middle, ∑ w ∈ univ.erase d, g.inc d w c) ≤ m * g.extra d := by
    unfold extra
    rw [mul_sum]
    apply sum_le_sum
    intro c h
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun w _ _ => g.inc_pos d w c)) ?_
    unfold inc
    rw [← sum_filter, show univ.filter (· ∈ g.preds c) = g.preds c by ext; simp,
      sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hm _ h) (le_max_left _ _)
  have hu := sum_le_sum (s := univ.erase d) fun w hw => g.point hd hf w (mem_erase.mp hw).1
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin, Nat.cast_sub (NeZero.one_le), Nat.cast_one, sum_add_distrib, sum_comm] at hu
  unfold weight at hc
  linarith only [hu, hi, hc]

end Graph

open Paper Linear Polar Twelve
variable {V : Type} [Fintype V] {k n : ℕ}

lemma joint_step (r : V → Fin k ↪ Fin n) (w c d : Fin n) :
    missed r c d - ahead r w c ≤ missed r w d := by
  classical
  unfold missed ahead
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  by_cases hi : w ∈ listed r i ∧ c ∉ listed r i
  · obtain ⟨j, _, hj⟩ := mem_map.mp hi.1
    have he : Above (r i) w c := hj ▸ above_of_missing j hi.2
    unfold hit
    split_ifs <;> norm_num
  · unfold hit
    split_ifs <;> norm_num; tauto

lemma joint_all {s : ℕ} (r : V → Fin k ↪ Fin n) (h : k + s = n) (c : Fin n) :
    ∑ w ∈ univ.erase c, missed r w c =
      (s - 1 : ℝ) * ((Fintype.card V : ℝ) - votes (listed r) c) := by
  have h1 (i : V) : ∑ w, (1 - hit (listed r) w i) = (s : ℝ) := by
    have hk : (k : ℝ) + s = n := by exact_mod_cast h
    simp [hit, sum_sub_distrib, show (listed r i).card = k by simp [listed]]
    linarith
  have hall : ∑ w, missed r w c = (s : ℝ) * ((Fintype.card V : ℝ) - votes (listed r) c) := by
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
lemma of_bad [Nonempty V] {s : ℕ} {L R : ℝ}
    (lo : 1.2365 ≤ L) (hi : L ≤ 1.238) (hr : (1 + L) * R = 1)
    (r : V → Fin k ↪ Fin n) (hk : 0 < k) (h : k + s = n)
    (bad : ∀ w, R * (Fintype.card V : ℝ) ≤ votes (listed r) w →
      ∃ c, w ≠ c ∧ L * ((Fintype.card V : ℝ) - firsts (first r hk) c) <
        ((Fintype.card V : ℝ) - ahead r w c)) : Nonempty (Graph n s R (2 - L)) := by
  classical
  let N : ℝ := Fintype.card V
  have hp : 0 < N := by unfold N; positivity
  let P := firsts (first r hk)
  let T := votes (listed r)
  have choice (w) : ∃ c, R ≤ T w / N →
      w ≠ c ∧ L * (N - P c) < (N - ahead r w c) := by
    by_cases hw : R ≤ T w / N
    · obtain ⟨c, hc⟩ := bad w (by
        rw [le_div_iff₀ hp] at hw
        change R * N ≤ T w
        linarith)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨w, fun hh => (hw hh).elim⟩
  choose b hb using choice
  have hR : 0 < R := pos_of_mul_pos_right (show 0 < (1+L)*R by linarith) (by linarith)
  have hr1 : R ≤ 0.4472 := by nlinarith
  have ht1 (c) : P c / N ≤ 1 := by
    rw [div_le_iff₀ hp, one_mul]
    have h1 : P c ≤ ∑ _ : V, (1 : ℝ) := by
      apply sum_le_sum
      intro i _
      split <;> norm_num
    simpa [N] using h1
  refine ⟨⟨fun w => P w / N, fun w => T w / N, fun w c => missed r w c / N, b,
    by nlinarith, hr1, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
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
    have h1 : T w ≤ ∑ _ : V, (1 : ℝ) := by
      unfold T votes hit
      apply sum_le_sum
      intro i _
      split <;> norm_num
    simpa [N] using h1
  · rw [← sum_div, div_eq_iff hp.ne', one_mul]
    unfold P firsts
    rw [sum_comm]
    simp [N]
  · have ht : ∑ w, T w = N * k := count (listed r) (by simp [listed])
    have he : (k : ℝ) + s = n := by exact_mod_cast h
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
    rw [← sum_div, joint_all r h, div_eq_iff hp.ne']
    change (s - 1 : ℝ) * (N - T c) = (s - 1 : ℝ) * (1 - T c / N) * N
    field_simp
  · intro w hw
    obtain ⟨hne, he⟩ := hb w hw
    have hm : P w ≤ ahead r w (b w) ∧ T w ≤ T (b w) + ahead r w (b w) :=
      margins r hk hne
    have hz : N - T (b w) - ahead r w (b w) ≤ missed r w (b w) := joint_lower r _ _
    have ha : ahead r w (b w) / N < 1 - L + L * (P (b w) / N) := by
      field_simp
      linarith
    have hF : ahead r w (b w) / N < f (P (b w) / N) := by
      unfold f
      linarith only [ha, mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr (ht1 (b w)))]
    have ht : T w / N ≤ T (b w) / N + ahead r w (b w) / N := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hm.2 hp.le
    have hpp : P w / N < f (P (b w) / N) := (div_le_div_of_nonneg_right hm.1 hp.le).trans_lt hF
    refine ⟨hpp, by linarith, ?_, ?_, ?_⟩
    · have hq := div_le_div_of_nonneg_right hz hp.le
      rw [sub_div, sub_div, div_self hp.ne'] at hq
      linarith
    · have hw' : ∀ u, R ≤ T u / N → P u / N < P (b u) / N := by
        intro u hu
        obtain ⟨hne',he'⟩ := hb u hu
        have hle : P u ≤ ahead r u (b u) := (margins r hk hne').1
        have h1 := (div_le_iff₀ hp).mp (ht1 (b u))
        exact (div_lt_div_iff_of_pos_right hp).mpr
          (by linarith only [he', hle,
            mul_nonneg (show 0 ≤ L - 1 by linarith) (show 0 ≤ N - P (b u) by linarith)])
      have hcap : P (b w) / N ≤ R := by
        obtain ⟨a,_,ha'⟩ := exists_max_image univ P ⟨w, mem_univ _⟩
        have hpa : P a ≤ T a := by
          apply sum_le_sum
          intro i _
          by_cases e : first r hk i = a
          · have hmem : a ∈ listed r i := mem_map.mpr ⟨_,mem_univ _,e⟩
            simp [e, hit, hmem]
          · rw [ite_eq_right e, hit]; split <;> norm_num
        refine (div_le_div_of_nonneg_right ((ha' _ (mem_univ _)).trans hpa) hp.le).trans ?_
        by_contra! hh
        exact (hw' a hh.le).not_ge (div_le_div_of_nonneg_right (ha' _ (mem_univ _)) hp.le)
      linarith only [ha, ht, hr, mul_le_mul_of_nonneg_left hcap (show 0 ≤ L by linarith)]
    · intro d
      have hq := div_le_div_of_nonneg_right (joint_step r w (b w) d) hp.le
      rw [sub_div] at hq
      linarith

variable {L : ℝ} (hL : 0 ≤ L)
include hL

lemma enough (σ : Profile k n) (S : Fin n → Prop) (w : Fin n)
    (h : (∑ i, gain (σ.report i) S w) ≤ L * ∑ i, base (σ.report i) S) :
    value σ S w ≤ ENNReal.ofReal (1 + 2 * L) := by
  apply (ratio_le (sum_nonneg fun i _ => add_nonneg (base_nonneg _ _)
    (mul_nonneg (by norm_num) (gain_nonneg _ _ _)))
    (sum_nonneg fun i _ => base_nonneg _ _) (by linarith : 1 ≤ 1 + 2 * L)).mpr
  rw [sum_add_distrib, ← mul_sum]
  linarith only [h]

lemma core (σ : Profile k n) {S : Fin n → Prop} {w : Fin n} (hw : S w) :
    value σ S w ≤ ENNReal.ofReal (1 + 2 * L) := by
  apply enough hL
  have h (i : σ.voters) : gain (σ.report i) S w = 0 :=
    ite_eq_left ⟨w, hw, Or.inl rfl⟩
  simp only [h, sum_const_zero]
  exact mul_nonneg hL (sum_nonneg fun i _ => base_nonneg _ _)

lemma approval_exact (σ : Profile k n) (hkn : k < n) (w : Fin n)
    (hw : (Fintype.card σ.voters : ℝ) ≤ (1 + L) * votes (listed σ.report) w) :
    value σ (fun d => d ≠ w) w ≤ ENNReal.ofReal (1 + 2 * L) := by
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
  apply enough hL
  change (∑ i, gain (σ.report i) S w) ≤ L * ∑ i, base (σ.report i) S
  linarith only [hw, mul_le_mul_of_nonneg_left h₁ hL, h₂]

lemma single (σ : Profile k n) (hk : 0 < k) {w c : Fin n}
    (h : ((Fintype.card σ.voters : ℝ) - ahead σ.report w c) ≤
      L * ((Fintype.card σ.voters : ℝ) - firsts (first σ.report hk) c)) :
    value σ (fun d => d = c) w ≤ ENNReal.ofReal (1 + 2 * L) := by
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
  apply enough hL
  exact h₄.trans
    (h.trans (mul_le_mul_of_nonneg_left h₃ hL))


omit hL

def slope : ℝ := (1 + Real.sqrt 353) / 16
def cut : ℝ := 4 * slope - 4.5

lemma slope_bounds : 1.2365 ≤ slope ∧ slope ≤ 1.238 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 353)
  have hp := Real.sqrt_nonneg 353
  unfold slope
  constructor <;> nlinarith

lemma cut_eq : (1 + slope) * cut = 1 := by
  unfold cut slope
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 353)]

def Range (n s : ℕ) : Prop :=
  (s = 2 ∧ 6 ≤ n) ∨ (s = 3 ∧ 10 ≤ n) ∨ (4 ≤ s ∧ 29 * s ≤ 5 * n + 33)

lemma impossible [NeZero n] {s : ℕ} (h : Range n s)
    (g : Graph n s cut (2 - slope)) : False := by
  have hs : (s : ℝ) = 2 ∨ 3 ≤ (s : ℝ) := by
    unfold Range at h
    rcases (show s = 2 ∨ 3 ≤ s by omega) with e|e
    · left; exact_mod_cast e
    · right; exact_mod_cast e
  have ht : 2 * cut + (n - 2 : ℝ) * (2 - slope) ≤ (n : ℝ) - s := by
    have hm : (6 : ℝ) ≤ n := by unfold Range at h; exact_mod_cast (show 6 ≤ n by omega)
    have hp := mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr slope_bounds.1)
    unfold cut
    rcases h with ⟨rfl,hn⟩ | ⟨rfl,hn⟩ | ⟨hs',hn⟩
    · push_cast; linarith [slope_bounds.2]
    · have h10 : (10 : ℝ) ≤ n := by exact_mod_cast hn
      push_cast
      linarith [mul_nonneg (sub_nonneg.mpr h10) (sub_nonneg.mpr slope_bounds.1)]
    · have h4 : (4 : ℝ) ≤ s := by exact_mod_cast hs'
      have h29 : 29 * (s : ℝ) ≤ 5 * n + 33 := by exact_mod_cast hn
      linarith [slope_bounds.2]
  by_cases e : s = 3
  · have h10 : (10 : ℝ) ≤ n := by unfold Range at h; exact_mod_cast (show 10 ≤ n by omega)
    have hm (c) (h' : c ∈ g.middle) : ((g.preds c).card : ℝ) ≤ 2 := by
      by_contra! hn
      have h3 : (3 : ℝ) ≤ (g.preds c).card := by
        have h2 : 2 < (g.preds c).card := by exact_mod_cast hn
        exact_mod_cast (show 3 ≤ (g.preds c).card by omega)
      have H := g.middle_indegree hs h'
      have hs3 : (s : ℝ) = 3 := by exact_mod_cast e
      linarith
    obtain ⟨E,h0,h1,hw⟩ := g.weighted ht hm
    rw [e] at hw
    push_cast at hw
    linarith
  obtain ⟨E,h0,h1,hw⟩ := g.weighted ht (fun _ h' => g.middle_indegree hs h')
  rcases h with ⟨rfl,hn⟩ | ⟨rfl,hn⟩ | ⟨hs',hn⟩
  · have h6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at hw
    linarith
  · contradiction
  · have h4 : (4 : ℝ) ≤ s := by exact_mod_cast hs'
    have h29 : 29 * (s : ℝ) ≤ 5 * n + 33 := by exact_mod_cast hn
    linarith only [h4, h29, hw, mul_nonneg (sub_nonneg.mpr h1)
      (show 0 ≤ 2.91 * ((s:ℝ) - 2) - 0.559 * s by linarith)]

theorem upper [NeZero n] {s : ℕ} (h : Range n s) (hkn : k + s = n) :
    Polar.W k n ≤ ENNReal.ofReal ((9 + Real.sqrt 353) / 8) := by
  have hk : 0 < k := by unfold Range at h; omega
  have hL : 0 ≤ slope := by linarith [slope_bounds.1]
  rw [show (9 + Real.sqrt 353) / 8 = 1 + 2 * slope by unfold slope; ring]
  apply iSup_le
  intro σ
  by_contra! hh
  -- Obtain the graph from failure of the two tests on this profile.
  have bad (w : Fin n) (hw : cut * (Fintype.card σ.voters : ℝ) ≤ votes (listed σ.report) w) :
      ∃ c, w ≠ c ∧ slope * ((Fintype.card σ.voters : ℝ) - firsts (first σ.report hk) c) <
        ((Fintype.card σ.voters : ℝ) - ahead σ.report w c) := by
    by_contra! he
    apply hh.not_ge
    apply iInf_le_of_le w
    apply sup_le <;> apply iSup_le <;> intro c
    · by_cases e : w = c
      · exact core hL σ e
      · exact single hL σ hk (he c e)
    · by_cases e : w = c
      · subst c
        apply approval_exact hL σ (by unfold Range at h; omega)
        have hh' := mul_le_mul_of_nonneg_left hw (by linarith : 0 ≤ 1 + slope)
        rwa [← mul_assoc, cut_eq, one_mul] at hh'
      · exact core hL σ e
  obtain ⟨g⟩ := of_bad slope_bounds.1 slope_bounds.2 cut_eq σ.report hk hkn bad
  exact impossible h g

end TopKVoting.Omissions

namespace TopKVoting.Biased
variable {k n s : ℕ} [NeZero n]

theorem bounds_omissions (h : Omissions.Range n s) (hkn : k + s = n) (hs : 3 ≤ s) :
    polarW k n ≤ ENNReal.ofReal ((9 + Real.sqrt 353) / 8) ∧
    ENNReal.ofReal ((9 + Real.sqrt 353) / 8) < ENNReal.ofReal (963 / 277) ∧
    ENNReal.ofReal (963 / 277) ≤ W k n ∧
    ENNReal.ofReal (963 / 277) ≤ Paper.W k n := by
  rw [polar_eq]
  have hk : 3 ≤ k := by unfold Omissions.Range at h; omega
  refine ⟨Omissions.upper h hkn, ?_, quantitative hk (by omega),
    Nonpolar.quantitative hk (by omega)⟩
  apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 963/277)).mpr
  have hb := Omissions.slope_bounds.2
  unfold Omissions.slope at hb
  linarith

theorem separation_omissions (h : Omissions.Range n s) (hkn : k + s = n) (hs : 3 ≤ s) :
    polarW k n < W k n := by
  obtain ⟨hu,hg,hl,_⟩ := bounds_omissions h hkn hs
  exact lt_of_le_of_lt hu (lt_of_lt_of_le hg hl)

theorem counterexample10 : polarW 7 10 < W 7 10 :=
  separation_omissions (s := 3) (Or.inr (Or.inl ⟨rfl,le_rfl⟩)) rfl le_rfl

end TopKVoting.Biased
