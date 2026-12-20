module

public import LeanSmallProblems.TopKVoting.Polar

/-!
# Polar metrics do not suffice for worst-case top-k distortion

Four blocks of voters. Three distinguished candidates are followed by
ordinary candidates. We realize the four attacks in the max-norm plane.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Nonpolar

variable {k n : ℕ}

def skip (b : Fin k ↪ Fin n) := b.trans (Fin.succEmb n)

def add (b : Fin k ↪ Fin n) : Fin (k + 1) ↪ Fin (n + 1) :=
  Fin.Embedding.cons (skip b) (a := 0) (by
    rintro ⟨j, h⟩
    exact (b j).succ_ne_zero h)

def Ordered (b : Fin k ↪ Fin n) (d : Fin n → ℝ) :=
  ∀ j c, (∀ l, b l = c → j ≤ l) → d (b j) ≤ d c

lemma add_ordered {b : Fin k ↪ Fin n} {d : Fin (n + 1) → ℝ}
    (h : ∀ c : Fin n, d 0 ≤ d c.succ) (ht : Ordered b (fun c => d c.succ)) :
    Ordered (add b) d := by
  intro j c hc
  cases j using Fin.cases with
  | zero =>
    cases c using Fin.cases with
    | zero => exact le_rfl
    | succ c => exact h c
  | succ j =>
    cases c using Fin.cases with
    | zero => exact absurd (hc 0 rfl) (by simp)
    | succ c =>
      apply ht j c
      intro l hl
      exact Fin.succ_le_succ_iff.mp (hc l.succ (by
        change (b l).succ = c.succ
        rw [hl]))

lemma skip_ordered {b : Fin k ↪ Fin n} {d : Fin (n + 1) → ℝ}
    (h : ∀ j, d (b j).succ ≤ d 0) (ht : Ordered b (fun c => d c.succ)) :
    Ordered (skip b) d := by
  intro j c hc
  cases c using Fin.cases with
  | zero => exact h j
  | succ c => exact ht j c fun l hl => hc l (congrArg Fin.succ hl)

abbrev Voters := Fin 223 ⊕ Fin 157 ⊕ Fin 75 ⊕ Fin 45

/-- The four prefixes are ABC, BC, C, and the empty prefix. -/
def report (h : k + 3 ≤ n) : Voters → Fin (k + 3) ↪ Fin (n + 3)
  | .inl _ => add (add (add (Fin.castLEEmb (show k ≤ n by omega))))
  | .inr (.inl _) => skip (add (add (Fin.castLEEmb (show k + 1 ≤ n by omega))))
  | .inr (.inr (.inl _)) => skip (skip (add (Fin.castLEEmb (show k + 2 ≤ n by omega))))
  | .inr (.inr (.inr _)) => skip (skip (skip (Fin.castLEEmb h)))

abbrev Point := ℝ × ℝ

def seats (a b c d : Point) : Voters → Point
  | .inl _ => a
  | .inr (.inl _) => b
  | .inr (.inr (.inl _)) => c
  | .inr (.inr (.inr _)) => d

def places (n : ℕ) (a b c d : Point) : Fin (n + 3) → Point :=
  Fin.cons a (Fin.cons b (Fin.cons c (fun _ => d)))

lemma total (a b c d p : Point) :
    cost (seats a b c d) p =
      223 * dist a p + (157 * dist b p + (75 * dist c p + 45 * dist d p)) := by
  unfold cost
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [seats]

def va := seats (1,0) (0,0) (0,0) (0,0)
def ua (n : ℕ) := places n (2,0) (0,0) (0,0) (0,0)
def vb := seats (0,0) (1,1) (-1,1) (-1,1)
def ub (n : ℕ) := places n (0,0) (2,0) (0,2) (0,2)
def vc := seats (-1,-1) (0,0) (1,1) (-1,1)
def uc (n : ℕ) := places n (0,-2) (0,0) (2,0) (0,2)
def vd := seats (-1,-1) (1,-1) (1,1) (2,0)
def ud (n : ℕ) := places n (-2,0) (0,-2) (0,0) (4,0)

structure Segment (b : Fin k ↪ Fin n) (d : Fin n → ℝ) (l u : ℝ) : Prop where
  order : Ordered b d
  lo : ∀ c, l ≤ d c
  hi : ∀ j, d (b j) ≤ u
  bounds : l ≤ u

lemma tail (b : Fin k ↪ Fin n) (x : ℝ) : Segment b (fun _ => x) x x :=
  ⟨fun _ _ _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, le_rfl⟩

lemma keep {b : Fin k ↪ Fin n} {d : Fin (n + 1) → ℝ} {l u : ℝ}
    (s : Segment b (fun c => d c.succ) l u) (h : d 0 ≤ l) :
    Segment (add b) d (d 0) u := by
  refine ⟨add_ordered (fun c => h.trans (s.lo c)) s.order, ?_, ?_, h.trans s.bounds⟩
  · intro c
    cases c using Fin.cases with
    | zero => exact le_rfl
    | succ c => exact h.trans (s.lo c)
  · intro j
    cases j using Fin.cases with
    | zero => exact h.trans s.bounds
    | succ j => exact s.hi j

lemma omitName {b : Fin k ↪ Fin n} {d : Fin (n + 1) → ℝ} {l u : ℝ}
    (s : Segment b (fun c => d c.succ) l u) (h : u ≤ d 0) :
    Segment (skip b) d l u := by
  refine ⟨skip_ordered (fun j => (s.hi j).trans h) s.order, ?_, s.hi, s.bounds⟩
  intro c
  cases c using Fin.cases with
  | zero => exact s.bounds.trans h
  | succ c => exact s.lo c

lemma aligned (h : k + 3 ≤ n) (a b c d x y z t : Point)
    (ha : dist a x ≤ dist a y ∧ dist a y ≤ dist a z ∧ dist a z ≤ dist a t)
    (hb : dist b y ≤ dist b z ∧ dist b z ≤ dist b t ∧ dist b t ≤ dist b x)
    (hc : dist c z ≤ dist c t ∧ dist c t ≤ dist c x ∧ dist c t ≤ dist c y)
    (hd : dist d t ≤ dist d x ∧ dist d t ≤ dist d y ∧ dist d t ≤ dist d z) :
    Consistent (report h) (seats a b c d) (places n x y z t) := by
  intro i
  change Ordered (report h i) (fun e => dist (seats a b c d i) (places n x y z t e))
  rcases i with i | i | i | i
  · exact (keep (keep (keep (tail _ (dist a t)) ha.2.2) ha.2.1) ha.1).order
  · exact (omitName (keep (keep (tail _ (dist b t)) hb.2.1) hb.1) hb.2.2).order
  · exact (omitName (omitName (keep (tail _ (dist c t)) hc.1) hc.2.2) hc.2.1).order
  · exact (omitName (omitName (omitName (tail _ (dist d t)) hd.2.2) hd.2.1) hd.1).order

lemma alignedA (h : k + 3 ≤ n) : Consistent (report h) va (ua n) := by
  apply aligned <;> norm_num [Prod.dist_eq, Real.dist_eq]

lemma alignedB (h : k + 3 ≤ n) : Consistent (report h) vb (ub n) := by
  apply aligned <;> norm_num [Prod.dist_eq, Real.dist_eq]

lemma alignedC (h : k + 3 ≤ n) : Consistent (report h) vc (uc n) := by
  apply aligned <;> norm_num [Prod.dist_eq, Real.dist_eq]

lemma alignedD (h : k + 3 ≤ n) : Consistent (report h) vd (ud n) := by
  apply aligned <;> norm_num [Prod.dist_eq, Real.dist_eq]

/-- The weakest of the four ratios is 963/277, from electing B. -/
theorem certificate (h : k + 3 ≤ n) {D : ℝ} (hD : D < 963 / 277) :
    ¬ Guarantee (k + 3) (n + 3) D := by
  intro hg
  obtain ⟨w, hw⟩ := hg Voters (report h)
  cases w using Fin.cases with
  | zero =>
    have he := hw Point va (ua n) (alignedA h) (0 : Fin (n + 2)).succ
    norm_num [va, ua, places, total, Prod.dist_eq, Real.dist_eq] at he
    linarith
  | succ j =>
    cases j using Fin.cases with
    | zero =>
      have he := hw Point vb (ub n) (alignedB h) 0
      norm_num [vb, ub, places, total, Prod.dist_eq, Real.dist_eq] at he
      linarith
    | succ l =>
      cases l using Fin.cases with
      | zero =>
        have he := hw Point vc (uc n) (alignedC h) (0 : Fin (n + 2)).succ
        simp only [uc, places, Fin.cons_succ, Fin.cons_zero] at he
        norm_num [vc, total, Prod.dist_eq, Real.dist_eq] at he
        linarith
      | succ e =>
        have he := hw Point vd (ud n) (alignedD h) (0 : Fin (n + 1)).succ.succ
        simp only [ud, places, Fin.cons_succ, Fin.cons_zero] at he
        norm_num [vd, total, Prod.dist_eq, Real.dist_eq] at he
        linarith

theorem failure (h : k + 3 ≤ n) : ¬ Guarantee (k + 3) (n + 3) Polar.bound :=
  certificate h (by norm_num [Polar.bound])

/-- A quantitative lower bound for any extended-real value that gives
a multiplicative guarantee. This applies to both unrestricted and biased costs. -/
theorem certificate_le [NeZero n] (hk : 3 ≤ k) (hkn : k + 3 ≤ n)
    (v : ENNReal) (hv : ∀ D : ℝ, 1 ≤ D → v ≤ ENNReal.ofReal D → Guarantee k n D) :
    ENNReal.ofReal (963 / 277) ≤ v := by
  by_contra! h
  have ht := ne_of_lt (h.trans ENNReal.ofReal_lt_top)
  have hl : max 1 v.toReal < 963 / 277 := by
    refine max_lt (by norm_num) (lt_of_not_ge fun he => h.not_ge ?_)
    exact (ENNReal.ofReal_le_ofReal he).trans (ENNReal.ofReal_toReal ht).le
  have hg := hv _ (le_max_left 1 v.toReal)
    ((ENNReal.ofReal_toReal ht).symm.le.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 3 := ⟨k - 3, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact certificate (by omega) hl hg

theorem quantitative [NeZero n] (hk : 3 ≤ k) (hkn : k + 3 ≤ n) :
    ENNReal.ofReal (963 / 277) ≤ Paper.W k n :=
  certificate_le hk hkn _ fun _ hD => (Paper.guarantee_iff hD).mpr

/-- The numerical guarantee in Anagnostides et al., Proposition 4.7,
would fail in this range. Their proposition is conditional. -/
theorem afp_bound_fails [NeZero n] (hk : 3 ≤ k) (hkn : k + 3 ≤ n)
    (hd : 277 * n < 310 * k) :
    ENNReal.ofReal (4 * (n : ℝ) / k - 1) < Paper.W k n := by
  apply lt_of_lt_of_le _ (quantitative hk hkn)
  rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 963 / 277)]
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hd' : 277 * (n : ℝ) < 310 * k := by exact_mod_cast hd
  rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
  linarith

theorem lower [NeZero n] (hk : 3 ≤ k) (hkn : k + 3 ≤ n) :
    ENNReal.ofReal Polar.bound < Paper.W k n :=
  lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 963 / 277)).mpr
    (by norm_num [Polar.bound])) (quantitative hk hkn)

/-- Negative answer to the first question of §6, for a whole range of k,n. -/
theorem separation [NeZero n] (hk : 3 ≤ k) (hkn : k + 3 ≤ n) (hd : 11 * n ≤ 12 * k) :
    Polar.W k n < Paper.W k n :=
  lt_of_le_of_lt (Polar.upper (by omega) (by omega) hd) (lower hk hkn)

theorem counterexample : Polar.W 33 36 < Paper.W 33 36 :=
  separation (by norm_num) (by norm_num) (by norm_num)

end TopKVoting.Nonpolar
