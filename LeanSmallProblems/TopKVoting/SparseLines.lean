module

public import LeanSmallProblems.TopKVoting.SparseSharing

/-! # What can be certified by splitting into single-anchor groups?

When any two distinct names occur together at most once, a positive
local price away from the anchor is supported on a single voter of the
group. At each cut, the mass awarded strictly above it is then limited
by the allowances at this cut. This holds for every split and all
tight or non-tight prices satisfying the support inequalities.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseLines
open SparseBlock SparseTerminal SparseSharing SparseAllowance SparseGate

variable (B : Block)

def Linear :=
  ∀ f a, f ≠ a → ∀ i j, i ∈ names B f → j ∈ names B f →
    i ∈ names B a → j ∈ names B a → i = j

def Level (t : ℝ) (u : B.V → B.A) :=
  ∀ i, i ∈ names B (u i) ∧
    ∀ a, i ∈ names B a → (mass B a ≤ t ↔ rank B i a ≤ rank B i (u i))

open scoped Classical in
def namesOn (i : B.V) := univ.filter fun a => i ∈ names B a

def small (t : ℝ) := univ.filter fun a => mass B a ≤ t

open scoped Classical in
def load (f : B.A) (w : B.V → ℝ) (q : B.A → ℝ) (t : ℝ) :=
  (∑ a ∈ univ \ small B t, q a) +
    if t < mass B f then (∑ i, w i) - ∑ a, q a else 0

variable {B} {t : ℝ} {u : B.V → B.A} {w : B.V → ℝ} {f : B.A}
  {z : B.A → B.V → ℝ}

open scoped Classical in
lemma add_up (G : Local B w) (hc : ∀ a, Covers (names B) (rank B) w a G.q (z a))
    (hl : Level B t u) (i : B.V) :
    w i - z (u i) i ≤ ∑ b ∈ namesOn B i ∩ small B t, G.q b := by
  classical
  have h := hc (u i) {i} (singleton_subset_iff.mpr (hl i).1)
  rw [sum_singleton] at h
  refine h.trans (sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => G.q0 b))
  intro b hb
  obtain ⟨j,hj,hR,hk⟩ := mem_prefix.mp hb
  obtain rfl := mem_singleton.mp hj
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hR⟩,
    mem_filter.mpr ⟨mem_univ _,((hl _).2 _ hR).mpr hk⟩⟩

open scoped Classical in
lemma many_small (G : Local B w) (hlin : Linear B)
    (hf : t < mass B f) :
    (∑ i ∈ names B f, ∑ a ∈ namesOn B i ∩ small B t, G.q a) ≤
      ∑ a ∈ small B t, G.q a := by
  classical
  have he (i : B.V) : (∑ a ∈ namesOn B i ∩ small B t, G.q a) =
      ∑ a ∈ small B t, if i ∈ names B a then G.q a else 0 := by
    rw [← sum_filter,inter_comm]
    exact sum_congr (by ext; simp [namesOn]) fun _ _ => rfl
  simp_rw [he]
  rw [sum_comm]
  refine sum_le_sum fun a ha => ?_
  have hne : f ≠ a := fun eq => (mem_filter.mp ha).2.not_gt (eq ▸ hf)
  by_cases h : ∃ i ∈ names B f, i ∈ names B a
  · obtain ⟨i,hi,hi'⟩ := h
    rw [sum_eq_single_of_mem i hi,ite_eq_left hi']
    exact fun j hj hne' => ite_eq_right (fun hj' => hne' (hlin f a hne j i hj hi hj' hi'))
  push Not at h
  rw [sum_eq_zero (fun i hi => ite_eq_right (h i hi))]
  exact G.q0 _

lemma one_voter (G : Local B w) (hlin : Linear B)
    (ha : ∀ i, 0 < w i → i ∈ names B f)
    {a : B.A} (hne : f ≠ a) (hqa : 0 < G.q a) :
    ∃ i ∈ names B f, i ∈ G.S a ∧ (∑ b ∈ G.P a, G.q b) ≤ w i := by
  classical
  have he : ∃ i ∈ G.S a, 0 < w i := by
    by_contra! hn
    have ht := single_le_sum (f := G.q) (fun b _ => G.q0 b) (G.self hqa)
    exact hqa.not_ge (ht.trans ((G.fit a hqa).trans (sum_nonpos hn)))
  obtain ⟨i,hi,hp⟩ := he
  refine ⟨i,ha i hp,hi,(G.fit a hqa).trans ?_⟩
  rw [← add_sum_erase _ _ hi]
  apply add_le_of_nonpos_right
  apply sum_nonpos
  intro j hj
  by_contra! hj'
  exact (mem_erase.mp hj).1 (hlin f a hne j i (ha j hj') (ha i hp)
    (G.sub a (mem_erase.mp hj).2) (G.sub a hi))

open scoped Classical in
lemma many_large (G : Local B w) (hlin : Linear B)
    (ha : ∀ i, 0 < w i → i ∈ names B f)
    (hf : mass B f ≤ t) :
    (∑ a ∈ univ \ small B t, G.q a) ≤
    ∑ i ∈ names B f, ∑ a ∈ namesOn B i \ small B t, G.q a := by
  classical
  have he (i : B.V) : (∑ a ∈ namesOn B i \ small B t, G.q a) =
      ∑ a ∈ univ \ small B t, if i ∈ names B a then G.q a else 0 := by
    rw [← sum_filter]
    exact sum_congr (by ext; simp [namesOn,and_comm]) fun _ _ => rfl
  simp_rw [he]
  rw [sum_comm]
  refine sum_le_sum fun a hmem => ?_
  have h0 (j : B.V) (_ : j ∈ names B f) : 0 ≤ if j ∈ names B a then G.q a else 0 := by
    split <;> first | exact G.q0 _ | exact le_rfl
  rcases (G.q0 a).eq_or_lt with heq|hq
  · exact heq.ge.trans (sum_nonneg h0)
  have hn : f ≠ a := fun h => (mem_sdiff.mp hmem).2 (mem_filter.mpr ⟨mem_univ _,h ▸ hf⟩)
  obtain ⟨i,hi,hsi,_⟩ := one_voter G hlin ha hn hq
  simpa only [ite_eq_left (G.sub _ hsi)] using single_le_sum h0 hi

open scoped Classical in
lemma last_price (G : Local B w) (hlin : Linear B)
    (ha : ∀ i, 0 < w i → i ∈ names B f)
    (hc : ∀ a, Covers (names B) (rank B) w a G.q (z a))
    (hz : ∀ a i, 0 ≤ z a i)
    (hl : Level B t u) (hf : mass B f ≤ t) {i : B.V} (hi : i ∈ names B f) :
    (∑ a ∈ namesOn B i \ small B t, G.q a) ≤ z (u i) i := by
  let L := (namesOn B i \ small B t).filter fun a => 0 < G.q a
  rcases L.eq_empty_or_nonempty with h|h
  · have he : ∀ a ∈ namesOn B i \ small B t, G.q a = 0 := by
      intro a ha'
      apply le_antisymm _ (G.q0 a)
      by_contra! hp
      have hh : a ∈ L := mem_filter.mpr ⟨ha',hp⟩
      simp [h] at hh
    rw [sum_eq_zero he]
    exact hz _ _
  obtain ⟨a,hA,hmax⟩ := exists_max_image L (rank B i) h
  obtain ⟨ha',hqa⟩ := mem_filter.mp hA
  obtain ⟨hAi,hAt⟩ := mem_sdiff.mp ha'
  have hRi : i ∈ names B a := (mem_filter.mp hAi).2
  have hne : f ≠ a := fun he => hAt (mem_filter.mpr ⟨mem_univ _,he ▸ hf⟩)
  obtain ⟨j,hj,hSj,hpj⟩ := one_voter G hlin ha hne hqa
  have hji := hlin f a hne j i hj hi (G.sub _ hSj) hRi
  subst j
  have hle : rank B i (u i) < rank B i a :=
    lt_of_not_ge fun h' => hAt (mem_filter.mpr ⟨mem_univ _,((hl i).2 a hRi).mpr h'⟩)
  have sub : (namesOn B i).filter (fun b => 0 < G.q b) ⊆ G.P a := by
    intro b hb
    obtain ⟨hb',hqb⟩ := mem_filter.mp hb
    have hR := (mem_filter.mp hb').2
    refine mem_prefix.mpr ⟨i,hSj,hR,?_⟩
    by_cases he : b ∈ small B t
    · exact (((hl i).2 b hR).mp (mem_filter.mp he).2).trans hle.le
    exact hmax b (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb',he⟩,hqb⟩)
  have hsum : (∑ b ∈ namesOn B i, G.q b) ≤ w i := by
    refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg sub (fun b _ _ => G.q0 b)).trans hpj)
    rw [sum_filter]
    exact sum_le_sum fun b _ => by split <;> order
  linarith only [hsum,add_up G hc hl i,sum_inter_add_sum_sdiff (namesOn B i) (small B t) G.q]

theorem limit (G : Local B w) (hlin : Linear B)
    (ha : ∀ i, 0 < w i → i ∈ names B f)
    (hc : ∀ a, Covers (names B) (rank B) w a G.q (z a))
    (hz : ∀ a i, 0 ≤ z a i) (hl : Level B t u) :
    load B f w G.q t ≤ ∑ i, z (u i) i := by
  classical
  unfold load
  split
  next hf =>
    have h0 : (∑ i, w i) ≤ ∑ i ∈ names B f, w i := by
      apply sum_le_sum_of_subset_of_nonpos (subset_univ _)
      intro i _ hn
      exact le_of_not_gt fun h => hn (ha i h)
    have h1 := sum_le_sum (s := names B f) fun i _ => add_up G hc hl i
    rw [sum_sub_distrib] at h1
    have h2 := sum_le_sum_of_subset_of_nonneg (f := fun i => z (u i) i)
      (subset_univ (names B f)) fun i _ _ => hz _ _
    have h3 := sum_inter_add_sum_sdiff univ (small B t) G.q
    rw [univ_inter] at h3
    linarith only [h0,h1,h2,h3,many_small G hlin hf]
  next hf =>
    rw [add_zero]
    exact (many_large G hlin ha (not_lt.mp hf)).trans
      ((sum_le_sum fun i hi => last_price G hlin ha hc hz hl (not_lt.mp hf) hi).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hz _ _))

end TopKVoting.SparseLines
