module

public import LeanSmallProblems.GillGap
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-!
# Two states for a small gap

A quantitative repair of the construction in Gill v4, Proposition 4.8, suggested
in the second independent review. Write q = rⁿ. The intercept (1-r²)q/2 equals
r(1-r)z at the reviewer's crossing point z = (rⁿ⁻¹ + rⁿ)/2 when n > 0.
-/

@[expose] public section
noncomputable section
namespace Gill.SmallGap
open List
variable {A : Type} {a b : A} {r q : ℝ} {n : ℕ}

open Classical in
/-- State zero has mass x. Extra letters reset that mass to zero. -/
def update (a b : A) (r q x : ℝ) (c : A) : ℝ :=
  if c = a then r * x else if c = b then r ^ 2 * x + (1 - r ^ 2) * q / 2 else 0

private theorem valid (a b : A) (hr : 0 ≤ r) (hu : r ≤ 1) (hq : 0 ≤ q) (ht : q ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) (c : A) :
    0 ≤ update a b r q x c ∧ update a b r q x c ≤ 1 := by
  have h : 0 ≤ 1 - r ^ 2 := sub_nonneg.mpr (pow_le_one₀ hr hu)
  unfold update
  split
  · exact ⟨by positivity, (mul_le_of_le_one_left hx hu).trans hy⟩
  split
  · constructor
    · positivity
    · nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg r),
        mul_le_mul_of_nonneg_left ht h]
  · exact ⟨le_rfl, zero_le_one⟩

def dist (x : ℝ) (i : Fin 2) : ℝ := if i = 0 then x else 1 - x

/-- For each letter the two entries in column zero are the values at 1 and 0. -/
def machine (a b : A) (hr : 0 ≤ r) (hu : r ≤ 1) (hq : 0 ≤ q) (ht : q ≤ 1) :
    PFA A 2 where
  start := dist 1
  nonneg i := by unfold dist; split <;> simp
  total := by simp [dist]
  P c i := dist (update a b r q (dist 1 i) c)
  pos c i j := by
    have v := valid a b hr hu hq ht (x := dist 1 i) (by unfold dist; split <;> simp)
      (by unfold dist; split <;> simp) c
    unfold dist
    split
    · exact v.1
    · exact sub_nonneg.mpr v.2
  row c i := by simp [Fin.sum_univ_two, dist]
  accept := dist 1
  binary i := by unfold dist; split <;> simp

theorem score_eq (a b : A) (hr : 0 ≤ r) (hu : r ≤ 1) (hq : 0 ≤ q) (ht : q ≤ 1)
    (w : List A) :
    (machine a b hr hu hq ht).score w = w.foldl (update a b r q) 1 := by
  let M := machine a b hr hu hq ht
  have step (c : A) (x : ℝ) :
      M.step c (dist x) = dist (update a b r q x c) := by
    funext j
    simp [PFA.step, M, machine, Fin.sum_univ_two, dist, update]
    split_ifs <;> ring
  suffices ∀ x, M.run w (dist x) = w.foldl (update a b r q) x from this 1
  induction w with
  | nil => intro x; simp [PFA.run, M, machine, dist]
  | cons c w ih => intro x; rw [PFA.run, step, ih, foldl_cons]

private def Leads (f : ℝ → A → ℝ) (w : List A) (d : ℝ) : Prop :=
  ∀ v : List A, v.length = w.length → v ≠ w → v.foldl f 1 + d ≤ w.foldl f 1

/-- Split at the last letter. A wrong last choice costs at least D. A correct
last choice preserves the slope times the previous deficit. -/
private theorem extend {f : ℝ → A → ℝ} {w : List A} {d D s : ℝ} {c : A}
    (h : Leads f w d) (hd : 0 ≤ d) (hs : 0 ≤ s) (cap : s * d ≤ D)
    (mono : ∀ x y, x ≤ y → ∀ l, f x l ≤ f y l)
    (slope : ∀ x y, f y c - f x c = s * (y - x))
    (best : ∀ l, l ≠ c → f (w.foldl f 1) l + D ≤ f (w.foldl f 1) c) :
    Leads f (w ++ [c]) (s * d) := by
  intro v
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v l _ =>
    intro hl hv
    have len : v.length = w.length := by simpa using hl
    simp only [foldl_append, foldl_cons, foldl_nil]
    by_cases eq : l = c
    · subst l
      have ne : v ≠ w := by rintro rfl; exact hv rfl
      linarith [slope (v.foldl f 1) (w.foldl f 1),
        mul_le_mul_of_nonneg_left (h v len ne) hs]
    · have le : v.foldl f 1 ≤ w.foldl f 1 := by
        by_cases e : v = w
        · exact e ▸ le_rfl
        · linarith [h v len e]
      exact (add_le_add (mono _ _ le l) cap).trans (best l eq)

private theorem increasing (hr : 0 ≤ r) (x y : ℝ) (h : x ≤ y) (c : A) :
    update a b r q x c ≤ update a b r q y c := by
  unfold update
  split_ifs
  · exact mul_le_mul_of_nonneg_left h hr
  · exact add_le_add_left (mul_le_mul_of_nonneg_left h (sq_nonneg r)) _
  · exact le_rfl

private theorem first (a b : A) (hr : 0 ≤ r) (hu : r ≤ 1) (j : ℕ) (hj : j ≤ n) :
    let f := update a b r (r ^ n)
    (replicate j a).foldl f 1 = r ^ j ∧
      Leads f (replicate j a) (r ^ j * (1 - r) ^ 2 / 2) := by
  induction j with
  | zero => simp [Leads]
  | succ j ih =>
    obtain ⟨val, lead⟩ := ih (by omega)
    have hq := pow_le_pow_of_le_one hr hu hj
    have hn := mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr
      (show r ^ 2 ≤ 1 from pow_le_one₀ hr hu))
    rw [replicate_succ']
    constructor
    · simp only [foldl_append, foldl_cons, foldl_nil, val]
      simp [update, pow_succ, mul_comm]
    · have step : r * (r ^ j * (1 - r) ^ 2 / 2) = r ^ (j+1) * (1 - r) ^ 2 / 2 := by
        rw [pow_succ]; ring
      rw [← step]
      refine extend lead (by positivity) hr (le_refl _) (increasing hr) ?_ ?_
      · intro x y; simp [update]; ring
      · intro l hl
        rw [val, step]
        have cmp : r ^ 2 * r ^ j + (1 - r ^ 2) * r ^ n / 2 + r^(j+1) * (1 - r) ^ 2 / 2 ≤
            r * r ^ j := by
          rw [pow_succ r j] at hn ⊢
          linarith
        simp only [update, ite_eq_right hl, ite_true]
        split
        · exact cmp
        · have h0 : 0 ≤ (1 - r ^ 2) * r ^ n :=
            mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hr hu)) (by positivity)
          linarith [show 0 ≤ r ^ 2 * r ^ j by positivity]

private theorem second (ab : a ≠ b) (hr : 0 ≤ r) (hu : r ≤ 1) (n m : ℕ) :
    let f := update a b r (r ^ n)
    let w := replicate n a ++ replicate m b
    0 ≤ w.foldl f 1 ∧ w.foldl f 1 ≤ r ^ n ∧
      Leads f w (r ^ (n + 2 * m) * (1 - r) ^ 2 / 2) := by
  let f := update a b r (r ^ n)
  have hp := sub_nonneg.mpr (show r ^ 2 ≤ 1 from pow_le_one₀ hr hu)
  induction m with
  | zero =>
    obtain ⟨val, lead⟩ := first a b hr hu n (le_refl n)
    simp only [replicate_zero, append_nil, val, mul_zero, Nat.add_zero]
    exact ⟨by positivity, le_rfl, lead⟩
  | succ m ih =>
    obtain ⟨lo, hi, lead⟩ := ih
    let x := (replicate n a ++ replicate m b).foldl f 1
    change 0 ≤ x at lo
    change x ≤ r ^ n at hi
    have step : r ^ 2 * (r ^ (n + 2 * m) * (1 - r) ^ 2 / 2) =
        r ^ (n + 2*(m+1)) * (1 - r) ^ 2 / 2 := by
      rw [show n + 2*(m+1) = 2 + (n + 2 * m) by omega, pow_add]; ring
    rw [replicate_succ' (a := b), ← append_assoc]
    have val : ((replicate n a ++ replicate m b) ++ [b]).foldl f 1 =
        r ^ 2 * x + (1-r ^ 2) * r ^ n / 2 := by
      simp only [foldl_append, foldl_cons, foldl_nil, x, f, update, ite_eq_right ab.symm, ite_true]
    refine ⟨?_, ?_, ?_⟩
    · rw [val]; positivity
    · rw [val]
      linarith [mul_le_mul_of_nonneg_left hi (sq_nonneg r),
        mul_nonneg hp (show 0 ≤ r ^ n by positivity)]
    · rw [← step]
      apply extend lead (by positivity) (sq_nonneg r) (D := r ^ n * (1 - r) ^ 2 / 2) _
        (increasing hr)
      · intro u v; simp [update, ab.symm]; ring
      · intro l hl
        change update a b r (r ^ n) x l + _ ≤ update a b r (r ^ n) x b
        have ha : r*x + r ^ n * (1 - r) ^ 2 / 2 ≤ r ^ 2*x + (1-r ^ 2) * r ^ n / 2 := by
          linarith [mul_le_mul_of_nonneg_left hi (mul_nonneg hr (sub_nonneg.mpr hu))]
        simp only [update, ite_eq_right ab.symm, ite_true, ite_eq_right hl]
        split
        · exact ha
        · linarith [mul_nonneg hr lo]
      · rw [step]
        have e := pow_le_pow_of_le_one hr hu (show n ≤ n + 2*(m+1) by omega)
        linarith [mul_le_mul_of_nonneg_right e (sq_nonneg (1-r))]

/-- One machine works for every suffix length m, including m = 0. -/
def witness (a b : A) (n : ℕ) (hr : 0 ≤ r) (hu : r ≤ 1) : PFA A 2 :=
  machine a b hr hu (pow_nonneg hr n) (pow_le_one₀ hr hu)

/-- Lower bound against every rival over the whole alphabet. -/
theorem margin (ab : a ≠ b) (hr : 0 ≤ r) (hu : r ≤ 1) (n m : ℕ) (v : List A)
    (hl : v.length = n + m) (hv : v ≠ replicate n a ++ replicate m b) :
    (witness a b n hr hu).score v + r ^ (n + 2 * m) * (1 - r) ^ 2 / 2 ≤
      (witness a b n hr hu).score (replicate n a ++ replicate m b) := by
  unfold witness
  rw [score_eq, score_eq]
  exact (second ab hr hu n m).2.2 v (by simpa using hl) hv

/-- For a nonempty first run the lower bound is attained by moving the boundary
one position to the left. This is an exact gap for this particular machine. -/
theorem attained (ab : a ≠ b) (hr : 0 ≤ r) (hu : r ≤ 1) (j m : ℕ) :
    let M := witness a b (j+1) hr hu
    let w := replicate (j+1) a ++ replicate m b
    let v := replicate j a ++ replicate (m+1) b
    v.length = w.length ∧ v ≠ w ∧
      M.score w - M.score v = r ^ (j+1 + 2 * m) * (1 - r) ^ 2 / 2 := by
  refine ⟨by simp; omega, ?_, ?_⟩
  · rw [replicate_succ' (a := a), replicate_succ (a := b), append_assoc]
    simp [ab.symm]
  · let f := update a b r (r^(j+1))
    have suffix (x y : ℝ) (k : ℕ) :
        (replicate k b).foldl f x - (replicate k b).foldl f y =
          r^(2 * k) * (x-y) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [replicate_succ', show 2*(k+1) = 2 + 2 * k by omega, pow_add]
        simp only [foldl_append, foldl_cons, foldl_nil]
        rw [mul_assoc, ← ih]
        simp only [f, update, ite_eq_right ab.symm, ite_true]
        ring
    dsimp only [witness]
    rw [score_eq, score_eq, replicate_succ (a := b), foldl_append, foldl_append, foldl_cons]
    rw [suffix, (first a b hr hu (j+1) le_rfl).1,
      (first (n := j+1) a b hr hu j (by omega)).1]
    simp only [update, ite_eq_right ab.symm, ite_true]
    rw [pow_add r (j+1), pow_succ r j]
    ring

private theorem minimal {w v : List A} {δ : ℝ} (hl : v.length = w.length)
    (hv : v ≠ w) (hd : 0 ≤ δ) (h : Can 2 w δ) : Exact 2 w δ := by
  refine ⟨h, ?_⟩
  intro k hk
  interval_cases k
  · exact no_zero
  rintro ⟨M, win⟩
  have flat (u : List A) (p : Fin 1 → ℝ) : M.run u p = p 0 * M.accept 0 := by
    induction u generalizing p with
    | nil => simp [PFA.run]
    | cons c u ih =>
      have one : M.P c 0 0 = 1 := by simpa using M.row c 0
      rw [PFA.run, ih]
      simp [PFA.step, one]
  have bad := win v hl hv
  unfold PFA.score at bad
  rw [flat, flat] at bad
  linarith

/-- Repair for all nonempty two-run words in Proposition 4.8. -/
theorem two_runs_zero (ab : a ≠ b) (n m : ℕ) (hne : 0 < n + m) :
    Exact 2 (replicate n a ++ replicate m b) 0 := by
  have other : ∃ v : List A, v.length = n + m ∧ v ≠ replicate n a ++ replicate m b := by
    cases n with
    | zero =>
      cases m with
      | zero => omega
      | succ m => exact ⟨replicate (m+1) a, by simp, by simp [replicate_succ, ab]⟩
    | succ n =>
      exact ⟨replicate (n+1+m) b, by simp, by
        rw [show n+1+m = (n+m)+1 by omega, replicate_succ, replicate_succ]
        simp [ab.symm]⟩
  obtain ⟨v, hl, hv⟩ := other
  refine minimal (v := v) (by simpa using hl) hv le_rfl
    ⟨witness a b n (r := 1/2) (by norm_num) (by norm_num), ?_⟩
  intro u h e
  have pos : 0 < (1/2 : ℝ) ^ (n + 2 * m) * (1-1/2)^2 / 2 := by positivity
  linarith [margin ab (r := 1/2) (by norm_num) (by norm_num) n m u (by simpa using h) e]

/-- Bernoulli gives rⁿ ≥ 1/2. The exact gap on equal runs is r^(3n)/(8n²). -/
theorem estimate (hn : 0 < n) :
    let r : ℝ := 1 - 1 / (2 * n)
    0 ≤ r ∧ r ≤ 1 ∧
    1 / (64 * (n : ℝ) ^ 2) ≤ r ^ (n + 2*n) * (1 - r) ^ 2 / 2 := by
  let r : ℝ := 1 - 1 / (2 * n)
  have one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have hu : r ≤ 1 := sub_le_self _ (by positivity)
  refine ⟨hr, hu, ?_⟩
  have b : 1 / 2 ≤ r ^ n := by
    apply le_trans _ (one_add_mul_sub_le_pow (show -1 ≤ r by linarith) n)
    unfold r
    field_simp
    linarith
  have cube : (1/2 : ℝ)^3 ≤ (r ^ n)^3 := by gcongr
  change _ ≤ r ^ (n + 2*n) * (1 - r) ^ 2 / 2
  rw [show n + 2*n = n*3 by omega, pow_mul, show 1-r = 1/(2*n) by unfold r; ring]
  calc
    _ = (1/2 : ℝ)^3 * (1/(2*n))^2 / 2 := by field_simp; ring
    _ ≤ _ := by gcongr

/-- The two-state optimum for a whole range of positive gaps and for gap zero. -/
theorem two_runs_small (ab : a ≠ b) (hn : 0 < n) {δ : ℝ}
    (hd : 0 ≤ δ) (hu : δ < 1 / (64 * (n : ℝ) ^ 2)) :
    Exact 2 (replicate n a ++ replicate n b) δ := by
  obtain ⟨h0, h1, cost⟩ := estimate hn
  have ne : replicate (n+n) b ≠ replicate n a ++ replicate n b := by
    intro eq
    cases n with
    | zero => omega
    | succ n =>
      simp only [replicate_succ, cons_append] at eq
      exact ab (List.cons.inj eq).1.symm
  refine minimal (by simp) ne hd ⟨witness a b n h0 h1, ?_⟩
  intro v hl hv
  linarith [margin ab h0 h1 n n v (by simpa using hl) hv]

end Gill.SmallGap
