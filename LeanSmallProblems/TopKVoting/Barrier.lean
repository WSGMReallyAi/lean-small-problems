module

public import LeanSmallProblems.TopKVoting.Paper

/-!
# A lower obstruction to the eventual top-k cutoff

Two distinguished candidates and three blocks of cyclic lists. All group
sizes are integers. The construction uses no limiting distribution.
-/

@[expose] public section
noncomputable section
open Finset
open TopKVoting.Linear (listed)

namespace TopKVoting.Barrier

variable {V : Type} [Fintype V] {m l k n : ℕ}

/-- The opponent can isolate a winner of below-average approval. -/
lemma necessary (r : V → Fin k ↪ Fin n) {w o : Fin n} (hne : o ≠ w)
    (hk : 0 < k)
    (h : ∀ (v : V → ℝ) (u : Fin n → ℝ), Consistent r v u →
      ∀ c, cost v (u w) ≤ (2 * n / (k : ℝ) - 1) * cost v (u c)) :
    Fintype.card V * (k : ℝ) ≤ n * votes (listed r) w := by
  let u (c : Fin n) : ℝ := if c = w then 2 else 0
  let v := hit (listed r) w
  have hc : Consistent r v u := by
    intro i j c _
    by_cases hi : w ∈ listed r i
    · simp only [v, hit, hi, ↓reduceIte, u, Real.dist_eq]
      split <;> split <;> norm_num
    · have hj : r i j ≠ w := fun he => hi (mem_map.mpr ⟨j, mem_univ _, he⟩)
      simp [v, hit, hi, u, hj]
  have ho : cost v (u o) = votes (listed r) w := by
    apply sum_congr rfl
    intro i _
    by_cases hi : w ∈ listed r i <;> norm_num [v, hit, u, hi, hne, Real.dist_eq]
  have hw : cost v (u w) = 2 * Fintype.card V - votes (listed r) w := by
    have he (i : V) : dist (v i) (u w) = 2 - v i := by
      by_cases hi : w ∈ listed r i <;> norm_num [v, hit, u, hi, Real.dist_eq]
    simp only [cost, he, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    unfold v votes
    ring
  have hh := h v u hc o
  rw [hw, ho, sub_mul, one_mul, div_mul_eq_mul_div, le_sub_iff_add_le,
    le_div_iff₀ (by positivity)] at hh
  linarith

/-- Number candidates starting with C and W, then the m ordinary ones. -/
def ordinary (m : ℕ) : Fin m ↪ Fin (m + 2) :=
  ⟨fun i => i.succ.succ, by intro i j h; simpa using h⟩

def special (m : ℕ) : Fin (m + 2) := (0 : Fin (m + 1)).succ

def addW (b : Fin l ↪ Fin m) : Fin (l + 1) ↪ Fin (m + 2) :=
  Fin.Embedding.cons (b.trans (ordinary m)) (a := special m) (by
    rintro ⟨i, hi⟩
    exact (b i).succ_ne_zero (Fin.succ_injective _ hi))

def addCW (b : Fin l ↪ Fin m) : Fin (l + 2) ↪ Fin (m + 2) :=
  Fin.Embedding.cons (addW b) (a := 0) (by
    rintro ⟨i, hi⟩
    cases i using Fin.cases <;> simp [addW, ordinary, special] at hi)

variable [NeZero m]

abbrev Voters (m x y z : ℕ) := (Fin x ⊕ Fin y ⊕ Fin z) × Fin m

def profile (h : l + 2 ≤ m) (x y z : ℕ) : Voters m x y z → Fin (l + 2) ↪ Fin (m + 2)
  | (.inl _, i) => addCW (cyclic (k := l) (by omega) i)
  | (.inr (.inl _), i) => addW (cyclic (k := l + 1) (by omega) i)
  | (.inr (.inr _), i) => (cyclic h i).trans (ordinary m)

omit [NeZero m] in
lemma mem_addW (b : Fin l ↪ Fin m) (c : Fin (m + 2)) :
    (∃ i, addW b i = c) ↔ special m = c ∨ ∃ i, ordinary m (b i) = c := by
  simp [addW, Fin.exists_fin_succ]

omit [NeZero m] in
lemma mem_addCW (b : Fin l ↪ Fin m) (c : Fin (m + 2)) :
    (∃ i, addCW b i = c) ↔ 0 = c ∨ special m = c ∨ ∃ i, ordinary m (b i) = c := by
  simp only [addCW, Fin.Embedding.coe_cons, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ,
    addW, Function.Embedding.trans_apply]

lemma counts (h : l + 2 ≤ m) (x y z : ℕ) (c : Fin m) :
    votes (listed (profile h x y z)) (ordinary m c) =
      x * (l : ℝ) + y * (l + 1 : ℝ) + z * (l + 2 : ℝ) := by
  have e₁ (b : Fin l ↪ Fin m) :
      (ordinary m c ∈ univ.map (addCW b)) ↔ c ∈ univ.map b := by
    simp only [mem_map, mem_univ, true_and, mem_addCW, (ordinary m).injective.eq_iff]
    have hs : special m ≠ ordinary m c := Ne.symm (fun e => c.succ_ne_zero (Fin.succ_injective _ e))
    have ht : 0 ≠ ordinary m c := c.succ.succ_ne_zero.symm
    simp [ht, hs]
  have e₂ (b : Fin (l + 1) ↪ Fin m) :
      (ordinary m c ∈ univ.map (addW b)) ↔ c ∈ univ.map b := by
    simp only [mem_map, mem_univ, true_and, mem_addW, (ordinary m).injective.eq_iff]
    have hs : special m ≠ ordinary m c := Ne.symm (fun e => c.succ_ne_zero (Fin.succ_injective _ e))
    simp [hs]
  have e₃ (b : Fin (l + 2) ↪ Fin m) :
      (ordinary m c ∈ univ.map (b.trans (ordinary m))) ↔ c ∈ univ.map b := by
    simp [(ordinary m).injective.eq_iff]
  unfold votes
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hb (j : ℕ) (hj : j ≤ m) :
      (∑ i, if c ∈ univ.map (cyclic hj i) then (1 : ℝ) else 0) = j :=
    balanced hj c
  simp only [hit, listed, profile, e₁, e₂, e₃, hb, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring


lemma countC (h : l + 2 ≤ m) (x y z : ℕ) :
    votes (listed (profile h x y z)) 0 = x * (m : ℝ) := by
  unfold votes
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [hit, listed, profile, mem_map, mem_univ, true_and, mem_addCW, mem_addW]
  simp [ordinary, special]


def positions (m : ℕ) (c : Fin (m + 2)) : ℝ × ℝ :=
  if c = 0 then (0, 0) else if c = special m then (2, 0) else (0, 2)

def seats {x y z : ℕ} : Voters m x y z → ℝ × ℝ
  | (.inl _, _) => (0, 0)
  | (.inr (.inl _), _) => (1, 1)
  | (.inr (.inr _), _) => (-1, 1)

lemma aligned (h : l + 2 ≤ m) (x y z : ℕ) :
    Consistent (profile h x y z) seats (positions m) := by
  rintro ⟨g, i⟩ j c hc
  rcases g with g | g | g
  · cases j using Fin.cases
    · simp [profile, addCW, seats, positions]
    · have hn : c ≠ 0 := by
        rintro rfl
        have hj := hc 0 (by simp [profile, addCW])
        simp at hj
      simp only [seats, positions, ite_eq_right hn]
      split_ifs <;> norm_num [Prod.dist_eq, Real.dist_eq]
  · simp only [seats, positions]
    split_ifs <;> norm_num [Prod.dist_eq, Real.dist_eq]
  · have he : profile h x y z (.inr (.inr g), i) j ≠ special m :=
      fun e => ((cyclic h i) j).succ_ne_zero (Fin.succ_injective _ e)
    simp only [seats, positions, ite_eq_right he]
    split_ifs <;> norm_num [Prod.dist_eq, Real.dist_eq]


omit [NeZero m] in
lemma costs (x y z : ℕ) :
    cost (seats (m := m) (x := x) (y := y) (z := z)) (positions m 0) = (y + (z : ℝ)) * m ∧
    cost (seats (m := m) (x := x) (y := y) (z := z)) (positions m (special m)) =
      (2 * x + y + 3 * (z : ℝ)) * m := by
  constructor <;> unfold cost <;>
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_sum_type] <;>
    norm_num [seats, positions, special, Prod.dist_eq, Real.dist_eq] <;> ring

lemma obstruct (h : l + 2 ≤ m) (x y z : ℕ) (hy : 0 < y)
    (hC : (m + 2 : ℝ) * x < (x + y + z : ℝ) * (l + 2 : ℝ))
    (hO : (m + 2 : ℝ) * (x * (l : ℝ) + y * (l + 1 : ℝ) + z * (l + 2 : ℝ)) <
      (x + y + z : ℝ) * m * (l + 2 : ℝ))
    (hW : (m + 2 : ℝ) * (y + z : ℝ) < (l + 2 : ℝ) * (x + y + 2 * (z : ℝ))) :
    ¬ Guarantee (l + 2) (m + 2) (2 * (m + 2 : ℝ) / (l + 2 : ℝ) - 1) := by
  have : NeZero y := ⟨hy.ne'⟩
  have hm : (0 : ℝ) < m := by exact_mod_cast (NeZero.pos m)
  intro hg
  obtain ⟨w, hw⟩ := hg _ (profile h x y z)
  have hl (o : Fin (m + 2)) (ho : o ≠ w) :=
    necessary (profile h x y z) ho (by omega) (fun v u hc => by simpa using hw ℝ v u hc)
  simp only [Voters, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hl
  cases w using Fin.cases with
  | zero =>
    have he := hl (special m) (Fin.succ_ne_zero _)
    rw [countC] at he
    linarith only [he, mul_lt_mul_of_pos_right hC hm]
  | succ j =>
    cases j using Fin.cases with
    | zero =>
      have he := hw _ seats (positions m) (aligned h x y z) 0
      change cost _ (positions m (special m)) ≤ _ at he
      rw [(costs (m := m) x y z).2, (costs (m := m) x y z).1, sub_mul, one_mul, div_mul_eq_mul_div,
        le_sub_iff_add_le, le_div_iff₀ (by positivity)] at he
      linarith only [he, mul_lt_mul_of_pos_right hW hm]
    | succ j =>
      have he := hl 0 (Fin.succ_ne_zero _).symm
      rw [show j.succ.succ = ordinary m j from rfl, counts] at he
      linarith

/-- With L repetitions the totals per rotation are kL−1, 3, (n−k)L−2.
This moves just enough approvals to make W the only viable winner. -/
theorem failure (hk : 2 ≤ k) (hn : k + 2 ≤ n)
    (hs : ((n : ℝ) - k) ^ 2 < n * (k : ℝ)) :
    ¬ Guarantee k n (2 * n / (k : ℝ) - 1) := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have : NeZero m := ⟨by omega⟩
  let L := (m + 2) + 2 * (l + 2) + 1
  let x := (l + 2) * L - 1
  let z := (m - l) * L - 2
  have hL : 1 ≤ L := by unfold L; omega
  have hx : (x : ℝ) = (l + 2 : ℝ) * L - 1 := by
    unfold x
    rw [Nat.cast_sub (by nlinarith : 1 ≤ (l + 2) * L)]
    push_cast
    rfl
  have hz : (z : ℝ) = ((m : ℝ) - l) * L - 2 := by
    have hm : 2 ≤ m - l := by omega
    unfold z
    rw [Nat.cast_sub (by nlinarith : 2 ≤ (m - l) * L), Nat.cast_mul,
      Nat.cast_sub (by omega : l ≤ m)]
    norm_num
  have hgap : (m - l) ^ 2 + 1 ≤ (m + 2) * (l + 2) := by
    have ht : (↑(m - l) : ℝ) ^ 2 < ↑(m + 2) * (↑(l + 2) : ℝ) := by
      rw [Nat.cast_sub (by omega : l ≤ m)]
      push_cast at hs ⊢
      linarith
    exact_mod_cast ht
  have hg : ((m : ℝ) - l) ^ 2 + 1 ≤ (m + 2 : ℝ) * (l + 2) := by
    have ht : (↑(m - l) : ℝ) ^ 2 + 1 ≤ ↑(m + 2) * (↑(l + 2) : ℝ) := by exact_mod_cast hgap
    rw [Nat.cast_sub (by omega : l ≤ m)] at ht
    push_cast at ht
    exact ht
  push_cast
  apply obstruct (by omega) x 3 z (by norm_num)
  · rw [hx, hz]
    norm_num
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · rw [hx, hz]
    norm_num
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · rw [hx, hz]
    have ht := mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ) L)
    norm_num
    have he : (L : ℝ) = (m + 2 : ℝ) + 2 * (l + 2 : ℝ) + 1 := by unfold L; push_cast; rfl
    linarith only [ht, he]


/-- Below the golden-ratio-squared multiple the approval bound is strict. -/
theorem strict [NeZero n] (hk : 2 ≤ k) (hn : k + 2 ≤ n)
    (hs : (n : ℝ) < (3 + Real.sqrt 5) / 2 * k) :
    ENNReal.ofReal (2 * n / (k : ℝ) - 1) < Paper.W k n := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (k : ℝ) + 2 ≤ n := by exact_mod_cast hn
  have hd : 1 ≤ 2 * n / (k : ℝ) - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    linarith
  apply lt_of_not_ge
  rw [← Paper.guarantee_iff hd]
  apply failure hk hn
  have h₅ : 1 < Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hpos : 0 < 2 * (n : ℝ) - 3 * k + Real.sqrt 5 * k := by nlinarith
  have hprod := mul_pos hpos (sub_pos.mpr hs)
  linarith only [hprod, congrArg (· * (k : ℝ) ^ 2)
    (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5))]

/-- Any valid last-exception cutoff must reach the obstruction. -/
theorem cutoff (hk : 2 ≤ k) {N : ℕ}
    (h : ∀ n : ℕ, ∀ [NeZero n], N < n →
      Paper.W k n = ENNReal.ofReal (2 * n / (k : ℝ) - 1)) :
    (3 + Real.sqrt 5) / 2 * k ≤ (N : ℝ) + 1 := by
  by_contra! he
  let n := max (k + 2) (N + 1)
  have hn : k + 2 ≤ n := le_max_left _ _
  have hN : N < n := Nat.lt_of_succ_le (le_max_right _ _)
  have : NeZero n := ⟨by omega⟩
  have hs : (n : ℝ) < (3 + Real.sqrt 5) / 2 * k := by
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have h₅ : 2 < Real.sqrt 5 := by
      nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    unfold n
    rw [Nat.cast_max, max_lt_iff]
    push_cast
    exact ⟨by nlinarith, he⟩
  exact (strict hk hn hs).ne (h n hN).symm

end TopKVoting.Barrier
