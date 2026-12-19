module

public import LeanSmallProblems.Gill

/-!
# A sharp obstruction at two states

For a two-letter word with distinct letters the best two-state gap falls from
one to one half as soon as a third letter is available. See Gill §4.4.
-/

@[expose] public section
noncomputable section
namespace Gill
variable {A : Type} {a b c : A} {δ : ℝ}

/-- With input probability p, the probability of being in the chosen state
after one step has slope in [-1,1]. -/
private theorem obstruction (f : A → ℝ → ℝ) (s : A → ℝ)
    (hs : ∀ d, -1 ≤ s d ∧ s d ≤ 1)
    (aff : ∀ d u v, f d u - f d v = s d * (u - v))
    {p x y z : ℝ} (hp : 0 ≤ p) (lx : 0 ≤ x) (ly : 0 ≤ y) (ux : x ≤ 1)
    (hx : f a p = x) (hy : f b p = y) (hz : f c p = z)
    (v : f b x ≤ 1) (lo : 0 ≤ f b y)
    (yy : f b y < f b x - 1 / 2) (zz : f b z < f b x - 1 / 2)
    (ax : f a x < f b x - 1 / 2) (ay : f a y < f b x - 1 / 2)
    (cx : f c x < f b x - 1 / 2) (cz : f c z < f b x - 1 / 2) : False := by
  -- If f d sends p to H but is small at both L and H, then p lies above H.
  have push (d : A) (L H : ℝ) (low : 0 ≤ L) (far : L + 1 / 2 < H)
      (eq : f d p = H) (l : f d L < 1 / 2) (h : f d H < 1 / 2) : H < p := by
    by_contra! ple
    rcases le_total 0 (s d) with pos | neg
    · nlinarith only [aff d p H, eq, h, low, far, mul_nonpos_of_nonneg_of_nonpos pos
        (sub_nonpos.mpr ple)]
    · nlinarith only [aff d p L, eq, l, far, mul_nonpos_of_nonpos_of_nonneg neg hp,
        mul_le_mul_of_nonneg_right (hs d).1 low]
  rcases le_total 0 (s b) with pos | neg
  · have order : y ≤ x := by
      by_contra! bad
      nlinarith [aff b x y]
    have far : y + 1 / 2 < x := by
      nlinarith [aff b x y, mul_le_mul_of_nonneg_right (hs b).2 (sub_nonneg.mpr order)]
    have lt := push a y x ly far hx (by linarith) (by linarith)
    nlinarith [aff b p x]
  · have order : x ≤ z := by
      by_contra! bad
      nlinarith [aff b x z]
    have far : x + 1 / 2 < z := by
      nlinarith [aff b x z, mul_le_mul_of_nonneg_right (hs b).1 (sub_nonneg.mpr order)]
    have lt := push c x z lx far hz (by linarith) (by linarith)
    have yx : x ≤ y := by
      by_contra! bad
      nlinarith [aff b x y]
    nlinarith [aff b p z, aff b x y,
      mul_le_mul_of_nonneg_right (hs b).1 (sub_nonneg.mpr yx)]

private theorem pair (M : PFA A 2) (i j : Fin 2)
    (sum : ∀ r : Fin 2 → ℝ, ∑ k, r k = r i + r j)
    (acc : M.accept i = 1) (rej : M.accept j = 0)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (h : M.Wins [a, b] δ) (hd : 1 / 2 ≤ δ) :
    False := by
  let f := fun (d : A) (u : ℝ) => u * M.P d i i + (1 - u) * M.P d j i
  let s := fun d => M.P d i i - M.P d j i
  have row (d : A) (l : Fin 2) : M.P d l i + M.P d l j = 1 :=
    (sum _).symm.trans (M.row d l)
  have step (d : A) (p : Fin 2 → ℝ) (ht : p i + p j = 1) :
      M.step d p i = f d (p i) := by
    unfold PFA.step f
    rw [sum, show 1 - p i = p j by linarith]
  have tot (d : A) : M.step d M.start i + M.step d M.start j = 1 := by
    simp only [PFA.step, sum]
    have t := (sum _).symm.trans M.total
    rw [add_add_add_comm, ← mul_add, ← mul_add, row, row, mul_one, mul_one]
    exact t
  have score (d e : A) : M.score [d, e] = f e (f d (M.start i)) := by
    simp only [PFA.score, PFA.run, sum, acc, rej, mul_one, mul_zero, add_zero]
    rw [step e _ (tot d), step d _ ((sum _).symm.trans M.total)]
  have bound (d e : A) (hn : [d, e] ≠ [a, b]) :
      f e (f d (M.start i)) < f b (f a (M.start i)) - 1 / 2 := by
    rw [← score, ← score]
    exact (h [d, e] rfl hn).trans_le (by linarith)
  have nn (d : A) (k : Fin 2) : 0 ≤ M.step d M.start k := by
    unfold PFA.step
    rw [sum]
    exact add_nonneg (mul_nonneg (M.nonneg _) (M.pos _ _ _))
      (mul_nonneg (M.nonneg _) (M.pos _ _ _))
  refine obstruction f s ?_ ?_ (M.nonneg i) (a := a) (b := b) (c := c) ?_ ?_ ?_ rfl rfl rfl ?_ ?_
    (bound b b (by simp [ab.symm])) (bound c b (by simp [ac.symm]))
    (bound a a (by simp [ab])) (bound b a (by simp [ab]))
    (bound a c (by simp [bc.symm])) (bound c c (by simp [ac.symm]))
  · intro d
    unfold s
    constructor <;> linarith [row d i, row d j, M.pos d i j, M.pos d j i, M.pos d i i, M.pos d j j]
  · intros
    unfold f s
    ring
  · rw [← step a _ ((sum _).symm.trans M.total)]
    exact nn a i
  · rw [← step b _ ((sum _).symm.trans M.total)]
    exact nn b i
  · rw [← step a _ ((sum _).symm.trans M.total)]
    linarith [tot a, nn a j]
  · rw [← step a _ ((sum _).symm.trans M.total)]
    unfold f
    have hc := tot a
    nlinarith [mul_le_mul_of_nonneg_left (show M.P b i i ≤ 1 by
      linarith [row b i, M.pos b i j]) (nn a i),
      mul_le_mul_of_nonneg_left (show M.P b j i ≤ 1 by
      linarith [row b j, M.pos b j j]) (show 0 ≤ 1 - M.step a M.start i by linarith [nn a j])]
  · rw [← step b _ ((sum _).symm.trans M.total)]
    unfold f
    exact add_nonneg (mul_nonneg (nn b i) (M.pos _ _ _))
      (mul_nonneg (by linarith [tot b, nn b j]) (M.pos _ _ _))

private theorem flat {n : ℕ} (M : PFA A n) (r : ℝ) (acc : ∀ i, M.accept i = r)
    (ab : a ≠ b) (hd : 0 ≤ δ) (h : M.Wins [a, b] δ) : False := by
  have const (w : List A) (p : Fin n → ℝ) : M.run w p = (∑ i, p i) * r := by
    induction w generalizing p with
    | nil => simp [PFA.run, acc, Finset.sum_mul]
    | cons d w ih =>
      rw [PFA.run, ih]
      simp only [PFA.step]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum, M.row]
  have bad := h [a, a] rfl (by simp [ab])
  unfold PFA.score at bad
  rw [const, const] at bad
  linarith

theorem no_one (ab : a ≠ b) (hd : 0 ≤ δ) : ¬Can 1 [a, b] δ := by
  rintro ⟨M, h⟩
  exact flat M (M.accept 0) (fun i => congrArg M.accept (Subsingleton.elim i 0)) ab hd h

/-- Only the scores on ab, bb, cb, aa, ba, ac and cc are needed for this bound. -/
theorem no_two (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (hd : 1 / 2 ≤ δ) :
    ¬Can 2 [a, b] δ := by
  rintro ⟨M, h⟩
  by_cases eq : M.accept 0 = M.accept 1
  · apply flat M (M.accept 1) _ ab (by linarith) h
    intro i
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact eq
    · rfl
  rcases M.binary 0 with h0 | h0
  · have h1 : M.accept 1 = 1 := (M.binary 1).resolve_left (fun he => eq (h0.trans he.symm))
    exact pair M 1 0 (fun r => by rw [Fin.sum_univ_two, add_comm]) h1 h0 ab ac bc h hd
  · have h1 : M.accept 1 = 0 := (M.binary 1).resolve_right (fun he => eq (h0.trans he.symm))
    exact pair M 0 1 Fin.sum_univ_two h0 h1 ab ac bc h hd

private def det {n : ℕ} (start goal : Fin n) (d : A → Fin n → Fin n) : PFA A n where
  start i := if start = i then 1 else 0
  nonneg i := by split <;> norm_num
  total := by simp
  P a i j := if d a i = j then 1 else 0
  pos a i j := by split <;> norm_num
  row a i := by simp
  accept i := if goal = i then 1 else 0
  binary i := by split <;> simp

private theorem det_score {n : ℕ} (start goal : Fin n) (d : A → Fin n → Fin n) (w : List A) :
    (det start goal d).score w =
      if goal = w.foldl (fun k a => d a k) start then 1 else 0 := by
  have go (a : A) (k : Fin n) :
      (det start goal d).step a (fun i => if k = i then 1 else 0) =
        fun i => if d a k = i then 1 else 0 := by
    funext j
    simp only [PFA.step, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    rfl
  suffices ∀ k : Fin n, (det start goal d).run w (fun i => if k = i then 1 else 0) =
      if goal = w.foldl (fun i a => d a i) k then 1 else 0 from this start
  induction w with
  | nil =>
    intro k
    simp only [PFA.run, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    rfl
  | cons a w ih =>
    intro k
    rw [PFA.run, go, ih]
    rfl

private theorem det_pair {n : ℕ} (start goal : Fin n) (d : A → Fin n → Fin n) (u v : A) :
    (det start goal d).score [u, v] = if goal = d v (d u start) then 1 else 0 :=
  det_score start goal d [u, v]

/-- A prefix chain with a rejecting sink realizes any target with gap one. -/
theorem finite (w : List A) (hd : δ < 1) : Can (w.length + 2) w δ := by
  classical
  let goal : Fin (w.length + 2) := ⟨w.length, by omega⟩
  let sink : Fin (w.length + 2) := ⟨w.length + 1, by omega⟩
  let d (x : A) (i : Fin (w.length + 2)) := if h : i.val < w.length then
    if x = w[i.val] then (⟨i.val + 1, by omega⟩ : Fin (w.length + 2)) else sink
    else sink
  let step := fun i x => d x i
  have dead (v : List A) : v.foldl step sink = sink := by
    induction v with
    | nil => rfl
    | cons x v ih =>
      rw [List.foldl_cons, show step sink x = sink by simp [step, d, sink]]
      exact ih
  have test (v : List A) (i : Fin (w.length + 2)) (hi : i.val ≤ w.length) :
      goal = v.foldl step i ↔ v = w.drop i.val := by
    have diff : goal ≠ sink := by simp [goal, sink]
    induction v generalizing i with
    | nil =>
      rw [List.foldl_nil, eq_comm (a := ([] : List A)), List.drop_eq_nil_iff, Fin.ext_iff]
      dsimp [goal]
      omega
    | cons x v ih =>
      rw [List.foldl_cons]
      by_cases lt : i.val < w.length
      · rw [List.drop_eq_getElem_cons lt, List.cons.injEq]
        dsimp only [step, d]
        rw [dite_eq_left lt]
        by_cases hx : x = w[i.val]
        · subst x
          rw [ite_eq_left rfl, and_iff_right rfl]
          exact ih ⟨i.val + 1, by omega⟩ lt
        · rw [ite_eq_right hx, dead]
          simp [diff, hx]
      · have eq := le_antisymm hi (le_of_not_gt lt)
        rw [show step i x = sink by simp [step, d, lt], dead, eq, List.drop_length]
        simp [diff]
  have ok (v : List A) : goal = v.foldl step 0 ↔ v = w := by
    simpa using test v 0 (by simp)
  refine ⟨det 0 goal d, fun v _ hn => ?_⟩
  rw [det_score, det_score, ite_eq_right (mt (ok v).mp hn), ite_eq_left ((ok w).mpr rfl)]
  linarith

private theorem perfect {n : ℕ} (start goal : Fin n) (d : A → Fin n → Fin n)
    (test : ∀ u v, goal = d v (d u start) ↔ u = a ∧ v = b)
    (hd : δ < 1) : Can n [a, b] δ := by
  refine ⟨det start goal d, fun w hl hn => ?_⟩
  obtain ⟨u, v, rfl⟩ : ∃ u v, w = [u, v] := by
    simpa using List.length_eq_two.mp hl
  rw [det_pair, det_pair, ite_eq_left ((test a b).mpr ⟨rfl, rfl⟩),
    ite_eq_right (fun he => hn (by obtain ⟨rfl, rfl⟩ := (test u v).mp he; rfl))]
  linarith

/-- The first symbol resets to state 0. The second swaps the two states. -/
theorem binary_two (hd : δ < 1) : Can 2 [false, true] δ := by
  apply perfect 0 1 (fun b i => if b then (if i = 0 then 1 else 0) else 0) _ hd
  intro u v
  simp
  grind

theorem three (hd : δ < 1) : Can 3 [a, b] δ := by
  classical
  -- State 2 is a sink. State 0 is both initial and accepting.
  let d := fun (u : A) (i : Fin 3) =>
    if i = 0 ∧ u = a then (1 : Fin 3) else if i = 1 ∧ u = b then 0 else 2
  apply perfect 0 0 d _ hd
  intro u v
  by_cases h : u = a <;> simp [d, h]

/-- The exact threshold over any enlarged alphabet. -/
theorem two_iff (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (hd : 0 ≤ δ) :
    Can 2 [a, b] δ ↔ δ < 1 / 2 := by
  refine ⟨fun h => lt_of_not_ge (fun he => no_two ab ac bc he h), fun h => ?_⟩
  let e : Bool ↪ A := ⟨fun x => if x then b else a, by
    intro x y
    dsimp only
    grind⟩
  have ht := transfer e (δ := 2 * δ) (by linarith) (binary_two (by linarith))
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at ht
  exact ht

/-- Exact state complexity, including the lower bound at all smaller sizes. -/
def Exact (n : ℕ) (w : List A) (δ : ℝ) := Can n w δ ∧ ∀ m < n, ¬Can m w δ

theorem exact_exists (w : List A) (hd : δ < 1) : ∃ n, Exact n w δ := by
  classical
  have ex : ∃ n, Can n w δ := ⟨_, finite w hd⟩
  exact ⟨Nat.find ex, Nat.find_spec ex, fun _ hm => Nat.find_min ex hm⟩

theorem no_zero {w : List A} : ¬Can 0 w δ := by
  rintro ⟨M, _⟩
  simpa using M.total

theorem exact_two (ab : a ≠ b) (hd : 0 ≤ δ) (h : Can 2 [a, b] δ) :
    Exact 2 [a, b] δ := by
  refine ⟨h, fun m hm => ?_⟩
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
  · exact no_zero
  · exact no_one ab hd

theorem separation (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (hd : 1 / 2 ≤ δ) (hu : δ < 1) :
    Exact 2 [false, true] δ ∧ Exact 3 [a, b] δ := by
  refine ⟨exact_two Bool.false_ne_true (by linarith) (binary_two hu), three hu, fun m hm => ?_⟩
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
  · exact no_zero
  · exact no_one ab (by linarith)
  · exact no_two ab ac bc hd

end Gill
