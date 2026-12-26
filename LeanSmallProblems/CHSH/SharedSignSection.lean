module
public import LeanSmallProblems.CHSH.Shared

/-! # Diagonal sections of sign simplices

I indexes sign vectors, J their coordinates. The cut at coordinate j is
the set of negative signs. The vectors u and v are the two scaled
endpoint distributions. Their defining properties are stated for an
arbitrary cut family, with no affine independence assumption. -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.SignSection

variable {I J : Type*} [Fintype I] [DecidableEq I]

structure Section (I J : Type*) [Fintype I] [DecidableEq I] where
  cut : J → Finset I
  u : I → ℝ
  v : I → ℝ
  hu : ∀ i, 0 ≤ u i
  hv : ∀ i, 0 ≤ v i
  covered : ∀ i, 0 < u i + v i
  uz : ∃ i, u i = 0
  vz : ∃ i, v i = 0
  ut : 2 < ∑ i, u i
  vt : 2 < ∑ i, v i
  uneg : ∀ a, ∑ i ∈ cut a, u i = 1
  vpos : ∀ a, ∑ i ∈ (cut a)ᶜ, v i = 1
  neg : ∀ i, ∃ a, i ∈ cut a
  pos : ∀ i, ∃ a, i ∉ cut a

variable (d : Section I J)

def dual : Section I J where
  cut a := (d.cut a)ᶜ
  u := d.v
  v := d.u
  hu := d.hv
  hv := d.hu
  covered := fun i => by rw [add_comm]; exact d.covered i
  uz := d.vz
  vz := d.uz
  ut := d.vt
  vt := d.ut
  uneg := d.vpos
  vpos := fun a => by rw [compl_compl, d.uneg]
  neg i := by simpa using d.pos i
  pos i := by simpa using d.neg i

def Large : Prop := (Fintype.card I : ℝ) < (∑ i, d.u i) + ∑ i, d.v i

theorem dual_large (h : Large d) : Large (dual d) := by
  unfold Large at *
  rw [add_comm]
  exact h

omit [Fintype I] [DecidableEq I] in
theorem pair_bound {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) {s : Finset I}
    {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) : f i + f j ≤ ∑ k ∈ s, f k := by
  classical
  have hs : ({i,j} : Finset I) ⊆ s := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl|rfl <;> assumption
  simpa [hne] using (sum_le_sum_of_subset_of_nonneg hs (f := f) (fun k _ _ => hf k))

theorem u_le (i : I) : d.u i ≤ 1 := by
  obtain ⟨a, ha⟩ := d.neg i
  exact (single_le_sum (fun j _ => d.hu j) ha).trans_eq (d.uneg a)

theorem v_le (i : I) : d.v i ≤ 1 := u_le (dual d) i

theorem neg_pair {a : J} {i j : I} (hi : i ∈ d.cut a) (hj : j ∈ d.cut a) (hne : i ≠ j) :
    d.u i + d.u j ≤ 1 :=
  (pair_bound d.hu hi hj hne).trans_eq (d.uneg a)

theorem pos_pair {a : J} {i j : I} (hi : i ∉ d.cut a) (hj : j ∉ d.cut a) (hne : i ≠ j) :
    d.v i + d.v j ≤ 1 :=
  (pair_bound d.hv (mem_compl.mpr hi) (mem_compl.mpr hj) hne).trans_eq (d.vpos a)

/-- Look at a column that is positive at a zero of the first endpoint.
One such column suffices for both integer capacity bounds. -/
theorem integer_capacity :
    ∃ k l : ℕ, k + l = Fintype.card I + 1 ∧ (∑ i, d.u i) ≤ k ∧ (∑ i, d.v i) ≤ l := by
  obtain ⟨i, hi⟩ := d.uz
  obtain ⟨a, ha⟩ := d.pos i
  refine ⟨(d.cut a)ᶜ.card, (d.cut a).card + 1, ?_, ?_, ?_⟩
  · rw [card_compl]
    have := card_le_univ (d.cut a)
    omega
  · have h := sum_le_card_nsmul ((d.cut a)ᶜ.erase i) d.u 1 (fun j _ => u_le d j)
    have h1 : i ∈ (d.cut a)ᶜ := mem_compl.mpr ha
    have h2 := card_pos.mpr (show (d.cut a)ᶜ.Nonempty from ⟨i, h1⟩)
    rw [sum_erase_eq_sub h1, hi, card_erase_of_mem h1, nsmul_eq_mul,
      Nat.cast_sub (by omega), Nat.cast_one] at h
    linarith [d.uneg a, sum_add_sum_compl (d.cut a) d.u]
  · have h := sum_le_card_nsmul (d.cut a) d.v 1 (fun j _ => v_le d j)
    rw [nsmul_eq_mul] at h
    push_cast
    linarith [d.vpos a, sum_add_sum_compl (d.cut a) d.v]

def loss (a : J) (i : I) : ℝ := if i ∈ d.cut a then 1 - d.v i else 1 - d.u i

theorem loss_nonneg (a : J) (i : I) : 0 ≤ loss d a i := by
  unfold loss
  split
  · exact sub_nonneg.mpr (v_le d i)
  · exact sub_nonneg.mpr (u_le d i)

theorem loss_sum (a : J) :
    ∑ i, loss d a i = (Fintype.card I : ℝ) + 2 - ∑ i, d.u i - ∑ i, d.v i := by
  rw [← sum_add_sum_compl (d.cut a) (loss d a)]
  have hl : ∑ i ∈ d.cut a, loss d a i = ∑ i ∈ d.cut a, (1 - d.v i) :=
    sum_congr rfl fun i h => by simp [loss, h]
  have hr : ∑ i ∈ (d.cut a)ᶜ, loss d a i = ∑ i ∈ (d.cut a)ᶜ, (1 - d.u i) :=
    sum_congr rfl fun i h => by simp [loss, mem_compl.mp h]
  rw [hl, hr, sum_sub_distrib, sum_sub_distrib]
  have h : (∑ _i ∈ d.cut a, (1:ℝ)) + ∑ _i ∈ (d.cut a)ᶜ, (1:ℝ) = Fintype.card I := by
    rw [sum_add_sum_compl]
    simp
  linarith [sum_add_sum_compl (d.cut a) d.u, sum_add_sum_compl (d.cut a) d.v,
    d.uneg a, d.vpos a]

theorem exceptional (h : Large d) {a : J} {i : I} (hi : loss d a i = 1) :
    ∑ j ∈ univ.erase i, loss d a j < 1 := by
  rw [sum_erase_eq_sub (mem_univ i), hi, loss_sum]
  unfold Large at h
  linarith

theorem exclude (h : Large d) {a : J} {i j : I} (hi : i ∈ d.cut a)
    (hv : d.v i = 0) (hu : d.u j = 0) : j ∈ d.cut a := by
  have hx := exceptional d h (i := i) (a := a) (by simp [loss, hi, hv])
  have hne : j ≠ i := by
    rintro rfl
    linarith [d.covered j]
  by_contra hj
  have hle := single_le_sum (f := loss d a) (fun k _ => loss_nonneg d a k)
    (mem_erase.mpr ⟨hne, mem_univ j⟩ : j ∈ univ.erase i)
  have hj' : loss d a j = 1 := by simp [loss, hj, hu]
  linarith

theorem outside (h : Large d) {a : J} {i j k : I} (hi : i ∈ d.cut a)
    (hv : d.v i = 0) (hj : j ∉ d.cut a) (hk : k ∉ d.cut a) (hne : j ≠ k) :
    1 < d.u j + d.u k := by
  have hx := exceptional d h (i := i) (a := a) (by simp [loss, hi, hv])
  have hji : j ≠ i := fun e => hj (e.symm ▸ hi)
  have hki : k ≠ i := fun e => hk (e.symm ▸ hi)
  have hle := pair_bound (loss_nonneg d a)
    (mem_erase.mpr ⟨hji, mem_univ j⟩ : j ∈ univ.erase i)
    (mem_erase.mpr ⟨hki, mem_univ k⟩) hne
  have ht := hle.trans_lt hx
  rw [loss, loss, ite_eq_right hj, ite_eq_right hk] at ht
  linarith

theorem inside (h : Large d) {b : J} {i j k : I} (hi : i ∉ d.cut b)
    (hu : d.u i = 0) (hj : j ∈ d.cut b) (hk : k ∈ d.cut b) (hne : j ≠ k) :
    1 < d.v j + d.v k :=
  outside (dual d) (dual_large d h) (a := b) (mem_compl.mpr hi) hu
    (notMem_compl.mpr hj) (notMem_compl.mpr hk) hne

omit [Fintype I] in
theorem sdiff_mass {f : I → ℝ} {A B : Finset I} (he : ∑ i ∈ A, f i = ∑ i ∈ B, f i) :
    ∑ i ∈ A \ B, f i = ∑ i ∈ B \ A, f i := by
  have h1 : A \ B = A \ (A ∩ B) := by ext; simp
  have h2 : B \ A = B \ (A ∩ B) := by ext; simp
  rw [h1, h2]
  linarith [sum_sdiff (f := f) (inter_subset_left (s₁ := A) (s₂ := B)),
    sum_sdiff (f := f) (inter_subset_right (s₁ := A) (s₂ := B))]

/-- Two coordinates witnessing the opposite zero weights differ at
precisely three vertices.  One goes with each endpoint and the remaining
one is common to both. -/
theorem exchange (h : Large d) {a b : J} {i j : I}
    (hi : i ∈ d.cut a) (hj : j ∉ d.cut b) (hv : d.v i = 0) (hu : d.u j = 0) :
    ∃ c, d.cut a \ d.cut b = {i,j} ∧ d.cut b \ d.cut a = {c} ∧
      d.u c = d.u i ∧ d.v c = d.v j := by
  have hja := exclude d h hi hv hu
  have hib : i ∉ d.cut b := fun e => hj (exclude d h e hv hu)
  have hij : i ≠ j := by
    rintro rfl
    linarith [d.covered i]
  have eq : d.cut a \ d.cut b = {i,j} := by
    ext x
    simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hxa, hxb⟩
      by_contra! hn
      have h1 := neg_pair d hxa hi hn.1
      have hp : loss d b j = 1 := by simp [loss, hj, hu]
      have ht := exceptional d h hp
      have hb := pair_bound (loss_nonneg d b)
        (mem_erase.mpr ⟨hn.2, mem_univ x⟩ : x ∈ univ.erase j)
        (mem_erase.mpr ⟨hij, mem_univ i⟩) hn.1
      have hb' := hb.trans_lt ht
      simp only [loss, hxb, hib, ite_false] at hb'
      linarith
    · rintro (rfl|rfl)
      · exact ⟨hi, hib⟩
      · exact ⟨hja, hj⟩
  have ht := sdiff_mass ((d.uneg b).trans (d.uneg a).symm)
  rw [eq, sum_pair hij, hu, add_zero] at ht
  have hpos : 0 < d.u i := by linarith [d.covered i]
  have hne : (d.cut b \ d.cut a).Nonempty := by
    exact nonempty_of_ne_empty (fun h0 => by rw [h0, sum_empty] at ht; linarith)
  obtain ⟨c, hc⟩ := hne
  have hs : d.cut b \ d.cut a = {c} := by
    ext x
    rw [mem_singleton]
    refine ⟨fun hx => ?_, by rintro rfl; exact hc⟩
    by_contra hxne
    have h1 := outside d h hi hv (mem_sdiff.mp hx).2 (mem_sdiff.mp hc).2 hxne
    exact h1.not_ge (neg_pair d (mem_sdiff.mp hx).1 (mem_sdiff.mp hc).1 hxne)
  rw [hs, sum_singleton] at ht
  have hvv := sdiff_mass ((d.vpos a).trans (d.vpos b).symm)
  rw [compl_sdiff_compl, compl_sdiff_compl, hs, eq, sum_singleton,
    sum_pair hij, hv, zero_add] at hvv
  exact ⟨c, eq, hs, ht, hvv⟩

end CHSH.Quantum.Shared.SignSection
