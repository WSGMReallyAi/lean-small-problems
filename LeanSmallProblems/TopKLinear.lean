module

public import LeanSmallProblems.TopKVoting

/-!
# A linear cutoff for top-k voting

All candidates with at least twice the average approval are shortlisted.
On this set use the token argument of Kizilkaya and Kempe (Plurality Veto).
For opponents outside the shortlist, compare the two voters' k-element lists.
-/

@[expose] public section
noncomputable section

open Finset
namespace TopKVoting.Linear

variable {V X : Type} [PseudoMetricSpace X] {k n : ℕ}
  {r : V → Fin k ↪ Fin n} {v : V → X} {u : Fin n → X} {w o : Fin n}

def listed (r : V → Fin k ↪ Fin n) (i : V) := univ.map (r i)

def rank (r : V → Fin k ↪ Fin n) (i : V) (c : Fin n) : ℕ :=
  if h : ∃ j, r i j = c then h.choose.val else k

lemma rank_at (i : V) (j : Fin k) : rank r i (r i j) = j.val := by
  have h : ∃ l, r i l = r i j := ⟨j, rfl⟩
  unfold rank
  rw [dite_eq_left h, (r i).injective h.choose_spec]

lemma ranked (hc : Consistent r v u) {i : V} {c e : Fin n}
    (h : rank r i c < k) (hle : rank r i c ≤ rank r i e) :
    dist (v i) (u c) ≤ dist (v i) (u e) := by
  have hh : ∃ j, r i j = c := by
    by_contra hn
    simp [rank, hn] at h
  obtain ⟨j, rfl⟩ := hh
  apply hc
  intro l hl
  rw [← hl, rank_at, rank_at] at hle
  exact hle

lemma listed_iff (i : V) (c : Fin n) : c ∈ listed r i ↔ rank r i c < k := by
  constructor
  · intro h
    obtain ⟨j, _, rfl⟩ := mem_map.mp h
    rw [rank_at]
    exact j.isLt
  · unfold rank
    split
    next h => exact fun _ => mem_map.mpr ⟨_, mem_univ _, h.choose_spec⟩
    next => simp

def extra (v : V → X) (u : Fin n → X) (w o : Fin n) (i : V) :=
  dist (v i) (u w) - dist (v i) (u o)

/-- If j omits o then j pays for the excess of every voter i listing w.
Some member of j's list is w or lies outside i's list. -/
lemma missing (hc : Consistent r v u) {i j : V}
    (hi : w ∈ listed r i) (hj : o ∉ listed r j) :
    extra v u w o i ≤ 2 * dist (v j) (u o) := by
  have hsub : ¬ listed r j ⊆ (listed r i).erase w := by
    intro hs
    have hlt := card_erase_lt_of_mem hi
    have he : (listed r i).card = (listed r j).card := by simp [listed]
    exact (not_le_of_gt hlt) (he.le.trans (card_le_card hs))
  obtain ⟨c, hjc, hic⟩ := not_subset.mp hsub
  have h₁ : dist (v i) (u w) ≤ dist (v i) (u c) := by
    rcases eq_or_ne c w with e|e
    · rw [e]
    · have hk := (listed_iff i w).mp hi
      exact ranked hc hk (hk.le.trans (le_of_not_gt fun h =>
        hic (mem_erase.mpr ⟨e, (listed_iff i c).mpr h⟩)))
  have h₂ : dist (v j) (u c) ≤ dist (v j) (u o) := by
    have hk := (listed_iff j c).mp hjc
    exact ranked hc hk (hk.le.trans (le_of_not_gt fun h => hj ((listed_iff j o).mpr h)))
  unfold extra
  linarith only [h₁, h₂, dist_triangle (v i) (u o) (u c), dist_triangle_left (u o) (u c) (v j)]

/-- One token per voter, labeled by that voter's favorite in the shortlist.
Remove a worst remaining token at each step. The last label works for
every subsequent choice of the two real-valued functions. -/
lemma veto {C : Type} (p : V → C → ℕ) (f : V → C)
    (I J : Finset V) (he : I.card = J.card) (hne : I.Nonempty) :
    ∃ l ∈ J, ∀ A B : V → ℝ,
      (∀ i ∈ I, ∀ j ∈ J, p i (f l) ≤ p i (f j) → A i ≤ B j) →
      ∑ i ∈ I, A i ≤ ∑ j ∈ J, B j := by
  classical
  induction I using Finset.induction_on generalizing J with
  | empty => simp at hne
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi] at he
    obtain ⟨j, hj, hmax⟩ := exists_max_image J (fun j => p i (f j))
      (card_pos.mp (by omega))
    by_cases hI : I.Nonempty
    · obtain ⟨l, hl, h⟩ := ih (J.erase j) (by rw [card_erase_of_mem hj]; omega) hI
      have hl' := (mem_erase.mp hl).2
      refine ⟨l, hl', ?_⟩
      intro A B hAB
      rw [sum_insert hi, ← add_sum_erase J B hj]
      exact add_le_add (hAB i (mem_insert_self _ _) j hj (hmax l hl'))
        (h A B fun a ha b hb => hAB a (mem_insert_of_mem ha) b (mem_erase.mp hb).2)
    · refine ⟨j, hj, ?_⟩
      intro A B hAB
      have h₀ := not_nonempty_iff_eq_empty.mp hI
      have h₁ : J.erase j = ∅ := card_eq_zero.mp (by
        rw [card_erase_of_mem hj, ← he, h₀, card_empty])
      rw [sum_insert hi, ← add_sum_erase J B hj, h₀, h₁, sum_empty, sum_empty]
      exact add_le_add_left (hAB i (mem_insert_self _ _) j hj le_rfl) _


variable [Fintype V]

def part (r : V → Fin k ↪ Fin n) (v : V → X) (u : Fin n → X) (w o : Fin n) :=
  ∑ i, hit (listed r) w i * extra v u w o i

/-- The shortlist winner is fixed before seeing either the metric or the opponent. -/
theorem shortlist [Nonempty V] (r : V → Fin k ↪ Fin n)
    (H : Finset (Fin n)) (hH : H.Nonempty) :
    ∃ w ∈ H, ∀ (Y : Type) [PseudoMetricSpace Y] (v : V → Y) (u : Fin n → Y),
      Consistent r v u → ∀ o ∈ H, part r v u w o ≤ 2 * cost v (u o) := by
  choose f hf hmin using fun i => exists_min_image H (rank r i) hH
  obtain ⟨l, _, hl⟩ := veto (rank r) f univ univ rfl univ_nonempty
  refine ⟨f l, hf l, ?_⟩
  intro Y inst v u hc o ho
  unfold cost part
  rw [mul_sum]
  apply hl
  intro i _ j _ hij
  by_cases hi : f l ∈ listed r i
  · rw [hit, ite_eq_left hi, one_mul]
    by_cases hj : o ∈ listed r j
    · have h₁ := ranked hc ((listed_iff i _).mp hi) hij
      have h₂ := hmin j o ho
      have h₃ := ranked hc (h₂.trans_lt ((listed_iff j _).mp hj)) h₂
      unfold extra
      linarith only [h₁, h₃, dist_triangle (v i) (u o) (u (f j)),
        dist_triangle_left (u o) (u (f j)) (v j)]
    · exact missing hc hi hj
  · rw [hit, ite_eq_right hi, zero_mul]
    positivity

lemma total_bound :
    cost v (u w) - cost v (u o) ≤
      (Fintype.card V - votes (listed r) w) * dist (u w) (u o) + part r v u w o := by
  have h (i : V) : extra v u w o i ≤ (1 - hit (listed r) w i) * dist (u w) (u o) +
      hit (listed r) w i * extra v u w o i := by
    by_cases hi : w ∈ listed r i
    · simp [hit, hi]
    · simp only [extra, hit, ite_eq_right hi, zero_mul]
      linarith [dist_triangle (v i) (u o) (u w), dist_comm (u w) (u o)]
  have hh := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    mul_one] at hh
  unfold cost
  rw [← sum_sub_distrib]
  exact hh


lemma charged :
    votes (listed r) w * dist (u w) (u o) ≤ 2 * cost v (u o) + part r v u w o := by
  have h (i : V) : hit (listed r) w i * dist (u w) (u o) ≤
      2 * dist (v i) (u o) + hit (listed r) w i * extra v u w o i := by
    by_cases hi : w ∈ listed r i
    · simp only [extra, hit, ite_eq_left hi]
      linarith only [dist_triangle_left (u w) (u o) (v i)]
    · simp [hit, hi]
  have hh := sum_le_sum (s := univ) fun i _ => h i
  rw [← sum_mul, sum_add_distrib, ← mul_sum] at hh
  exact hh

variable {a : ℝ}

theorem high (ha : 0 < a) (ha' : 2 * a ≤ 1)
    (hw : 2 * a * Fintype.card V ≤ votes (listed r) w)
    (hm : part r v u w o ≤ 2 * cost v (u o)) :
    cost v (u w) ≤ (2 / a - 1) * cost v (u o) := by
  have h := total_bound (r := r) (v := v) (u := u) (w := w) (o := o)
  have h₁ := charged (r := r) (v := v) (u := u) (w := w) (o := o)
  rw [sub_mul, one_mul, div_mul_eq_mul_div, le_sub_iff_add_le, le_div_iff₀ ha]
  linarith only [mul_le_mul_of_nonneg_left (h.trans (add_le_add le_rfl hm)) ha.le,
    mul_le_mul_of_nonneg_right hw (dist_nonneg (x := u w) (y := u o)),
    mul_le_mul_of_nonneg_left (h₁.trans (add_le_add le_rfl hm)) (sub_nonneg.mpr ha')]

omit [Fintype V] in
/-- The two sets of ballots may overlap. Their intersection has nonpositive excess. -/
lemma charge {P Q : V → Finset (Fin n)} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (i : V) {Z : ℝ} (hz : 0 ≤ Z)
    (h₀ : w ∈ P i → o ∉ Q i → extra v u w o i ≤ 0)
    (h₁ : w ∈ P i → extra v u w o i ≤ Z)
    (h₂ : o ∉ Q i → Z ≤ 2 * dist (v i) (u o)) :
    a * extra v u w o i - (1 - a) * (2 * dist (v i) (u o)) ≤
      a * dist (u w) (u o) - hit P w i * (dist (u w) (u o) - Z) -
      (1 - hit Q o i) * ((1 - a) * Z) := by
  have ht : extra v u w o i ≤ dist (u w) (u o) := by
    unfold extra
    linarith only [dist_triangle (v i) (u o) (u w), dist_comm (u w) (u o)]
  have hd : dist (u w) (u o) - extra v u w o i ≤ 2 * dist (v i) (u o) := by
    unfold extra
    linarith only [dist_triangle_left (u w) (u o) (v i)]
  have he := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr ha')
  by_cases hw : w ∈ P i
  · by_cases ho : o ∈ Q i
    · simp only [hit, ite_eq_left hw, ite_eq_left ho]
      linarith only [he, h₁ hw]
    · specialize h₀ hw ho
      simp only [hit, ite_eq_left hw, ite_eq_right ho]
      linarith only [he, h₀, mul_nonneg ha hz]
  · have h := mul_le_mul_of_nonneg_left ht ha
    by_cases ho : o ∈ Q i
    · simp only [hit, ite_eq_right hw, ite_eq_left ho]
      linarith only [h, mul_nonneg (sub_nonneg.mpr ha') (dist_nonneg (x := v i) (y := u o))]
    · simp only [hit, ite_eq_right hw, ite_eq_right ho]
      linarith only [h, mul_le_mul_of_nonneg_left (h₂ ho) (sub_nonneg.mpr ha')]


theorem two_sets [Nonempty V] {P Q : V → Finset (Fin n)}
    (h₀ : ∀ i, w ∈ P i → o ∉ Q i → extra v u w o i ≤ 0)
    (hp : ∀ i j, w ∈ P i → o ∉ Q j → extra v u w o i ≤ 2 * dist (v j) (u o))
    (ha : 0 < a) (ha' : a ≤ 1)
    (hw : Fintype.card V * a ≤ votes P w)
    (ho : Fintype.card V * a ≤ (Fintype.card V - votes Q o) * (1 - a)) :
    cost v (u w) ≤ (2 / a - 1) * cost v (u o) := by
  obtain ⟨j, _, hm⟩ := exists_max_image univ
    (fun i => hit P w i * extra v u w o i) univ_nonempty
  let Z := max 0 (hit P w j * extra v u w o j)
  have hz : 0 ≤ Z := le_max_left _ _
  have hD : Z ≤ dist (u w) (u o) := by
    apply max_le dist_nonneg
    by_cases hj : w ∈ P j
    · simp only [hit, ite_eq_left hj, extra]
      linarith only [dist_triangle (v j) (u o) (u w), dist_comm (u o) (u w)]
    · simp [hit, hj]
  have h₁ (i : V) (hi : w ∈ P i) : extra v u w o i ≤ Z := by
    apply le_trans _ (le_max_right _ _)
    simpa only [hit, ite_eq_left hi, one_mul] using hm i (mem_univ i)
  have h₂ (i : V) (hi : o ∉ Q i) : Z ≤ 2 * dist (v i) (u o) := by
    apply max_le (by positivity)
    by_cases hj : w ∈ P j
    · rw [hit, ite_eq_left hj, one_mul]
      exact hp j i hj hi
    · simp [hit, hj]
  have hh := sum_le_sum (s := univ) fun i _ =>
    charge ha.le ha' i hz (h₀ i) (h₁ i) (h₂ i)
  simp only [extra, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ,
    nsmul_eq_mul, mul_one] at hh
  rw [sub_mul, one_mul, div_mul_eq_mul_div, le_sub_iff_add_le, le_div_iff₀ ha]
  unfold votes at hw ho
  unfold cost
  linarith only [hh, mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hD),
    mul_le_mul_of_nonneg_right ho hz]

omit [Fintype V] in
/-- Charge simultaneously for listing w and omitting o. When both occur
on the same ballot, the actual excess is nonpositive. -/
lemma local_bound (hc : Consistent r v u) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (i : V) {Z : ℝ} (hz : 0 ≤ Z)
    (h₁ : w ∈ listed r i → extra v u w o i ≤ Z)
    (h₂ : o ∉ listed r i → Z ≤ 2 * dist (v i) (u o)) :
    a * extra v u w o i - (1 - a) * (2 * dist (v i) (u o)) ≤
      a * dist (u w) (u o) - hit (listed r) w i * (dist (u w) (u o) - Z) -
      (1 - hit (listed r) o i) * ((1 - a) * Z) := by
  apply charge ha ha' i hz _ h₁ h₂
  intro hw ho
  have h := (listed_iff i w).mp hw
  exact sub_nonpos.mpr (ranked hc h (h.le.trans (not_lt.mp (mt (listed_iff i o).mpr ho))))

theorem low [Nonempty V] (hc : Consistent r v u) (ha : 0 < a) (ha' : a ≤ 1)
    (hw : Fintype.card V * a ≤ votes (listed r) w)
    (ho : Fintype.card V * a ≤ (Fintype.card V - votes (listed r) o) * (1 - a)) :
    cost v (u w) ≤ (2 / a - 1) * cost v (u o) := by
  apply two_sets _ (fun _ _ => missing hc) ha ha' hw ho
  intro i hi hj
  have h := (listed_iff i w).mp hi
  exact sub_nonpos.mpr (ranked hc h (h.le.trans (not_lt.mp (mt (listed_iff i o).mpr hj))))

theorem upper (hk : 1 ≤ k) (hn : (2 + Real.sqrt 2) * k ≤ (n : ℝ)) :
    Guarantee k n (2 * n / (k : ℝ) - 1) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn : 2 * (k : ℝ) ≤ n := by nlinarith [Real.sqrt_nonneg 2]
  have hn0 : (0 : ℝ) < n := by linarith
  have : NeZero n := ⟨by exact_mod_cast hn0.ne'⟩
  let a := (k : ℝ) / n
  have ha : 0 < a := by unfold a; positivity
  have he : (n : ℝ) * a = k := mul_div_cancel₀ _ hn0.ne'
  have ha' : 2 * a ≤ 1 := by
    apply (mul_le_mul_iff_right₀ hn0).mp
    linarith
  have hsize : a ≤ (1 - 2 * a) * (1 - a) := by
    have h : (2 + Real.sqrt 2) * a ≤ 1 := by
      unfold a
      rw [← mul_div_assoc, div_le_iff₀ hn0]
      linarith
    have hl : Real.sqrt 2 * a ≤ 1 - 2 * a := by linarith
    have hsq := pow_le_pow_left₀ (by positivity) hl 2
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    linarith
  intro V inst ne r
  let H := univ.filter fun c => 2 * a * Fintype.card V ≤ votes (listed r) c
  have hsmall (o : Fin n) (ho : o ∉ H) :
      Fintype.card V * a ≤ (Fintype.card V - votes (listed r) o) * (1 - a) := by
    have hx : votes (listed r) o < 2 * a * Fintype.card V :=
      lt_of_not_ge fun h => ho (mem_filter.mpr ⟨mem_univ _, h⟩)
    linarith only [mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg (Fintype.card V)),
      mul_le_mul_of_nonneg_right hx.le (by linarith : 0 ≤ 1 - a)]
  rw [show 2 * n / (k : ℝ) = 2 / a by unfold a; rw [div_div_eq_mul_div]]
  by_cases hH : H.Nonempty
  · obtain ⟨w, hw, h⟩ := shortlist r H hH
    have h₂ := (mem_filter.mp hw).2
    refine ⟨w, ?_⟩
    intro Y instY v u hc o
    by_cases ho : o ∈ H
    · exact high ha ha' h₂ (h Y v u hc o ho)
    · exact low hc ha (by linarith) (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)])
        (hsmall o ho)
  · obtain ⟨w, hw⟩ := many (k := k) (listed r) (by simp [listed]) a (by simpa using he)
    refine ⟨w, ?_⟩
    intro Y instY v u hc o
    exact low hc ha (by linarith) hw (hsmall o fun ho => hH ⟨o,ho⟩)

theorem sharp (hk : 1 ≤ k) (hn : (2 + Real.sqrt 2) * k ≤ (n : ℝ)) :
    IsLeast {D : ℝ | Guarantee k n D} (2 * n / (k : ℝ) - 1) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn : (k : ℝ) < n := by nlinarith [Real.sqrt_nonneg 2]
  exact ⟨upper hk hn, fun _ h => lower hk (by exact_mod_cast hkn) h⟩

end TopKVoting.Linear
