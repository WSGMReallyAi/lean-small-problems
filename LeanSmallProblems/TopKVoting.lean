module

public import Mathlib

/-!
# Deterministic metric distortion for large top-k elections

Sun and Zhu, arXiv:2607.03564v2, final question of the discussion.
Only first-place votes and unordered approvals are needed for the upper bound.
-/

@[expose] public section
noncomputable section

open Finset
namespace TopKVoting

variable {C V X : Type} [Fintype V] [DecidableEq C] [PseudoMetricSpace X]
  {k n : ℕ}

def hit (P : V → Finset C) (w : C) (i : V) : ℝ := if w ∈ P i then 1 else 0
def votes (P : V → Finset C) (w : C) : ℝ := ∑ i, hit P w i
def firsts (f : V → C) (w : C) : ℝ := ∑ i, if f i = w then (1 : ℝ) else 0
def cost (v : V → X) (x : X) := ∑ i, dist (v i) x

lemma count [Fintype C] (P : V → Finset C) (h : ∀ i, (P i).card = k) :
    ∑ w, votes P w = (Fintype.card V : ℝ) * k := by
  unfold votes hit
  rw [sum_comm]
  simp [h]

lemma many [Fintype C] [Nonempty C] (P : V → Finset C) (h : ∀ i, (P i).card = k)
    (a : ℝ) (ha : Fintype.card C * a = (k : ℝ)) :
    ∃ w, Fintype.card V * a ≤ votes P w := by
  by_contra! hn
  have hh := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => hn i)
  rw [count P h, sum_const, card_univ, nsmul_eq_mul] at hh
  linarith only [hh, congrArg (· * (Fintype.card V : ℝ)) ha]

/-- If a set of k-1 candidates covers few first choices, many voters
have their first choice outside that set. -/
lemma outside (f : V → C) (a : ℝ)
    (hf : ∀ w, firsts f w ≤ Fintype.card V * a) (S : Finset C) :
    (Fintype.card V : ℝ) * (1 - S.card * a) ≤
      ∑ i, if f i ∈ S then (0 : ℝ) else 1 := by
  have h := sum_le_sum (s := S) (fun w _ => hf w)
  unfold firsts at h
  rw [sum_comm, sum_const, nsmul_eq_mul] at h
  have he : (∑ i, ∑ w ∈ S, if f i = w then (1 : ℝ) else 0) +
      (∑ i, if f i ∈ S then (0 : ℝ) else 1) = Fintype.card V := by
    rw [← sum_add_distrib]
    have hi (i : V) : (∑ w ∈ S, if f i = w then (1 : ℝ) else 0) +
        (if f i ∈ S then (0 : ℝ) else 1) = 1 := by
      by_cases hi : f i ∈ S <;> simp [hi]
    simp_rw [hi]
    simp
  linarith

/-- The two estimates used for every opponent. The term Z bounds the
winner's excess cost on ballots that include the winner. -/
lemma aggregate (P : V → Finset C) (w : C) (v : V → X) (W O : X)
    (a Z : ℝ) (hu : Fintype.card V * a ≤ votes P w)
    (hz : Z ≤ dist W O) (hz' : ∀ i, w ∈ P i → dist (v i) W - dist (v i) O ≤ Z) :
    cost v W - cost v O ≤ Fintype.card V * ((1 - a) * dist W O + a * Z) := by
  have hh : ∀ i, dist (v i) W - dist (v i) O ≤
      dist W O - hit P w i * (dist W O - Z) := by
    intro i
    by_cases h : w ∈ P i
    · simpa [hit, h] using hz' i h
    · have hd := dist_triangle (v i) O W
      rw [dist_comm O W] at hd
      simp only [hit, ite_eq_right h, zero_mul]
      linarith
  have h := sum_le_sum (s := univ) fun i _ => hh i
  simp only [sum_sub_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul] at h
  unfold cost
  unfold votes at hu
  linarith only [h, mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hz)]

lemma finish {a N D Z A B : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hN : 0 ≤ N)
    (hZ : 0 ≤ Z) (hsize : a ^ 2 ≤ (1 - a) * (1 - (k + 1 : ℝ) * a))
    (hx : A - B ≤ N * ((1 - a) * D + a * Z))
    (hy : N * (a * D + (1 - (k + 1 : ℝ) * a) * Z) ≤ 2 * B) :
    A ≤ (2 / a - 1) * B := by
  rw [sub_mul, one_mul, div_mul_eq_mul_div, le_sub_iff_add_le, le_div_iff₀ ha]
  linarith only [mul_le_mul_of_nonneg_left hx ha.le,
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ha'),
    mul_le_mul_of_nonneg_right hsize (mul_nonneg hN hZ)]


lemma combine (P : V → Finset C) (w : C) (v : V → X) (W O : X)
    {a Z : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hsize : a ^ 2 ≤ (1 - a) * (1 - (k + 1 : ℝ) * a))
    (hu : Fintype.card V * a ≤ votes P w)
    (hz0 : 0 ≤ Z) (hz : Z ≤ dist W O)
    (hz' : ∀ i, w ∈ P i → dist (v i) W - dist (v i) O ≤ Z)
    (g : V → ℝ) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (hG : Fintype.card V * (1 - (k - 1 : ℝ) * a) ≤ ∑ i, g i)
    (h : ∀ i, g i * Z ≤ 2 * dist (v i) O) :
    cost v W ≤ (2 / a - 1) * cost v O := by
  apply finish ha ha' (Nat.cast_nonneg _) hz0 hsize (aggregate P w v W O a Z hu hz hz')
  let T := max 0 (dist W O - 2 * Z)
  have hi (i : V) : g i * Z + hit P w i * T ≤ 2 * dist (v i) O := by
    by_cases hwi : w ∈ P i
    · simp only [hit, ite_eq_left hwi, one_mul]
      unfold T
      rw [add_max, max_le_iff]
      constructor
      · simpa using h i
      · linarith only [mul_le_mul_of_nonneg_right (hg i).2 hz0,
          hz' i hwi, dist_triangle_left W O (v i)]
    · simpa [hit, hwi] using h i
  have hm := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum] at hm
  unfold votes at hu
  unfold cost
  have hT : 0 ≤ T := le_max_left _ _
  have ht : dist W O - 2 * Z ≤ T := le_max_right _ _
  linarith only [hm, mul_le_mul_of_nonneg_right hG hz0,
    mul_le_mul_of_nonneg_right hu hT,
    mul_le_mul_of_nonneg_left ht (mul_nonneg (Nat.cast_nonneg (Fintype.card V)) ha.le)]


omit [DecidableEq C] in
/-- Pick using only the reports, with a guarantee for every subsequent
placement and every comparison candidate. -/
theorem choose [Fintype C] [Nonempty C] [Nonempty V] (P : V → Finset C) (f : V → C)
    (hP : ∀ i, (P i).card = k) (hk : 1 ≤ k)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (he : Fintype.card C * a = (k : ℝ))
    (hsize : a ^ 2 ≤ (1 - a) * (1 - (k + 1 : ℝ) * a)) :
    ∃ w : C, ∀ (Y : Type) [PseudoMetricSpace Y] (v : V → Y) (u : C → Y),
      (∀ i c, dist (v i) (u (f i)) ≤ dist (v i) (u c)) →
      (∀ i c e, c ∈ P i → e ∉ P i → dist (v i) (u c) ≤ dist (v i) (u e)) →
      ∀ o, cost v (u w) ≤ (2 / a - 1) * cost v (u o) := by
  classical
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  by_cases hf : ∃ w, Fintype.card V * a ≤ firsts f w
  · obtain ⟨w, hw⟩ := hf
    refine ⟨w, ?_⟩
    intro Y inst v u hfirst _ o
    let Q (i : V) := ({f i} : Finset C)
    have hq : Fintype.card V * a ≤ votes Q w := by
      simpa [votes, hit, Q, firsts, eq_comm] using hw
    apply combine Q w v (u w) (u o) ha ha' hsize hq le_rfl dist_nonneg _
      (fun _ => 1) (by simp)
    · simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
      apply mul_le_of_le_one_right (by positivity)
      nlinarith
    · intro i
      simp
    · intro i hi
      rw [show w = f i from mem_singleton.mp hi]
      exact sub_nonpos.mpr (hfirst i o)
  push Not at hf
  obtain ⟨w, hw⟩ := many P hP a he
  refine ⟨w, ?_⟩
  intro Y inst v u hfirst horder o
  have hne : (univ.filter fun i => w ∈ P i).Nonempty := by
    by_contra hh
    have hh' : ∀ i, w ∉ P i := by
      exact fun i hi => hh ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    have hp : 0 < (Fintype.card V : ℝ) * a := by positivity
    simp [votes, hit, hh'] at hw
    linarith
  obtain ⟨i, hi, hm⟩ := exists_max_image _ (fun j => dist (v j) (u w) - dist (v j) (u o)) hne
  have hiw := (mem_filter.mp hi).2
  let S := (P i).erase w
  let Z := max 0 (dist (v i) (u w) - dist (v i) (u o))
  have hz : Z ≤ dist (u w) (u o) := by
    apply max_le dist_nonneg
    linarith [dist_triangle (v i) (u o) (u w), dist_comm (u w) (u o)]
  have hg := outside f a (fun c => (hf c).le) S
  rw [show S.card = k - 1 by simp [S, card_erase_of_mem hiw, hP],
    Nat.cast_sub hk, Nat.cast_one] at hg
  refine combine P w v (u w) (u o) ha ha' hsize hw (le_max_left _ _) hz
    (fun j hj => (hm j (mem_filter.mpr ⟨mem_univ _, hj⟩)).trans (le_max_right _ _))
    (fun j => if f j ∈ S then 0 else 1) (by intro j; split <;> norm_num) hg ?_
  intro j
  split
  · rw [zero_mul]; positivity
  next hj =>
    rw [one_mul]
    have hcomp : dist (v i) (u w) ≤ dist (v i) (u (f j)) := by
      by_cases e : f j = w
      · rw [e]
      exact horder i w (f j) hiw (fun h => hj (mem_erase.mpr ⟨e,h⟩))
    apply max_le (by positivity)
    linarith only [hcomp, dist_triangle (v i) (u o) (u (f j)),
      dist_triangle_left (u o) (u (f j)) (v j), hfirst j o]


/-- The reported top k is ordered. A ranked candidate must be at least
as close as any later or unranked candidate. Ties are allowed. -/
def Consistent (r : V → Fin k ↪ Fin n) (v : V → X) (u : Fin n → X) : Prop :=
  ∀ i j c, (∀ l, r i l = c → j ≤ l) → dist (v i) (u (r i j)) ≤ dist (v i) (u c)

/-- A deterministic winner can be chosen on each profile before the metric
is known. We compare to every candidate to avoid division by zero. -/
def Guarantee (k n : ℕ) (D : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (r : V → Fin k ↪ Fin n),
    ∃ w : Fin n, ∀ (Y : Type) [PseudoMetricSpace Y] (v : V → Y) (u : Fin n → Y),
      Consistent r v u → ∀ o, cost v (u w) ≤ D * cost v (u o)

theorem upper (hk : 1 ≤ k) (hn : k ^ 2 + k + 1 ≤ n) :
    Guarantee k n (2 * n / (k : ℝ) - 1) := by
  have hkn : k < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hn' : (k : ℝ)^2 + k + 1 ≤ n := by exact_mod_cast hn
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by linarith [sq_nonneg (k : ℝ)]
  let a := (k : ℝ) / n
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := by
    rw [show a = (k : ℝ) / n from rfl, div_le_iff₀ hn0]
    nlinarith
  have he : (n : ℝ) * a = k := mul_div_cancel₀ _ hn0.ne'
  have hs : a ^ 2 ≤ (1 - a) * (1 - (k + 1 : ℝ) * a) := by
    have h : (k : ℝ)^2 ≤ (n - k : ℝ) * (n - (k + 1 : ℝ) * k) := by
      have : 1 ≤ (n : ℝ) - (k + 1 : ℝ) * k := by linarith
      nlinarith [mul_le_mul_of_nonneg_left this (by nlinarith : 0 ≤ (n : ℝ) - k)]
    unfold a
    field_simp
    linarith
  intro V inst ne r
  let P (i : V) := univ.map (r i)
  let f (i : V) := r i ⟨0, hk⟩
  obtain ⟨w, hw⟩ := choose P f (by simp [P]) hk ha ha' (by simpa using he) hs
  refine ⟨w, ?_⟩
  intro Y instY v u hc o
  rw [show 2 * n / (k : ℝ) = 2 / a by unfold a; rw [div_div_eq_mul_div]]
  apply hw Y v u _ _ o
  · exact fun i c => hc i ⟨0, hk⟩ c fun _ _ => Nat.zero_le _
  · intro i c e hi hj
    obtain ⟨j, _, rfl⟩ := mem_map.mp hi
    exact hc i j e fun l hl => (hj (mem_map.mpr ⟨l, mem_univ _, hl⟩)).elim

/-- Cyclic profile used in Sun and Zhu's Corollary 4. -/
def cyclic [NeZero n] (h : k ≤ n) (i : Fin n) : Fin k ↪ Fin n where
  toFun j := i + Fin.castLE h j
  inj' := by
    intro j l he
    have hh : Fin.castLE h j = Fin.castLE h l := add_left_cancel he
    exact Fin.ext (congrArg (fun z : Fin n => z.val) hh)

def ballot [NeZero n] (h : k ≤ n) (i : Fin n) := univ.map (cyclic h i)

lemma balanced [NeZero n] (h : k ≤ n) (w : Fin n) :
    votes (ballot h) w = k := by
  have aux (i : Fin n) :
      hit (ballot h) w i = ∑ j : Fin k, if i + Fin.castLE h j = w then (1 : ℝ) else 0 := by
    have he := sum_map univ (cyclic h i) (fun c => if c = w then (1 : ℝ) else 0)
    rw [Finset.sum_ite_eq'] at he
    refine he.trans (sum_congr rfl ?_)
    intro j _
    by_cases hj : i + Fin.castLE h j = w <;> simp [cyclic, hj]
  unfold votes
  simp_rw [aux]
  rw [sum_comm]
  simp [← eq_sub_iff_add_eq]


/-- The lower bound already holds for actual line placements. -/
theorem lower (hk : 1 ≤ k) (hn : k < n) {D : ℝ} (h : Guarantee k n D) :
    2 * n / (k : ℝ) - 1 ≤ D := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨w, hw⟩ := h (Fin n) (cyclic hn.le)
  obtain ⟨o, ho⟩ := exists_ne w
  let u (c : Fin n) : ℝ := if c = w then 2 else 0
  let v := hit (ballot hn.le) w
  have hc : Consistent (cyclic hn.le) v u := by
    intro i j c _
    have hm : cyclic hn.le i j ∈ ballot hn.le i := mem_map.mpr ⟨j, mem_univ _, rfl⟩
    by_cases hi : w ∈ ballot hn.le i
    · simp only [v, hit, hi, ↓reduceIte, u, Real.dist_eq]
      split <;> split <;> norm_num
    · have hj : cyclic hn.le i j ≠ w := fun he => hi (he ▸ hm)
      simp [v, hit, hi, u, hj]
  have hv : ∑ i, v i = k := balanced hn.le w
  have hcost : cost v (u o) = k := by
    rw [← hv]
    apply sum_congr rfl
    intro i _
    by_cases hi : w ∈ ballot hn.le i <;> norm_num [v, hit, u, hi, ho, Real.dist_eq]
  have hwin : cost v (u w) = 2 * (n : ℝ) - k := by
    have he (i : Fin n) : dist (v i) (u w) = 2 - v i := by
      by_cases hi : w ∈ ballot hn.le i <;> norm_num [v, hit, u, hi, Real.dist_eq]
    simp only [cost, he, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, hv, mul_comm]
  have hh := hw ℝ v u hc o
  rw [hwin, hcost] at hh
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  linarith

/-- Answers the eventual equality question. No minimal cutoff is claimed. -/
theorem sharp (hk : 1 ≤ k) (hn : k ^ 2 + k + 1 ≤ n) :
    IsLeast {D : ℝ | Guarantee k n D} (2 * n / (k : ℝ) - 1) :=
  ⟨upper hk hn, fun _ h => lower hk (by omega) h⟩

end TopKVoting
