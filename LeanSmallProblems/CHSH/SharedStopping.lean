module
public import LeanSmallProblems.CHSH.SharedSpectral

/-! # Noncommutative sums stopped at the first conflicting letter

A word is indexed in operator order, newest letter first. Its support records
the distinct letters, with multiplicities retained in the operator product.
-/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace CHSH.Quantum.Shared.Stopping

variable {L A I : Type*} [Fintype L] [DecidableEq L] [Ring A]

def letters {n : ℕ} (w : Fin n → L) := univ.image w

def word (B : L → A) : (n : ℕ) → (Fin n → L) → A
  | 0, _ => 1
  | n + 1, w => B (w 0) * word B n (Fin.tail w)

open Classical in
def words (B : L → A) (ok : Finset L → Prop) (n : ℕ) :=
  ∑ w : Fin n → L, if ok (letters w) then word B n w else 0

open Classical in
/-- Sum with the first violation at time n+1. -/
def first (B : L → A) (ok : Finset L → Prop) (n : ℕ) :=
  ∑ x : L, ∑ w : Fin n → L,
    if ok (letters w) ∧ ¬ok (insert x (letters w)) then B x * word B n w else 0

omit [Fintype L] in
lemma letters_cons {n : ℕ} (x : L) (w : Fin n → L) :
    letters (Fin.cons x w : Fin (n+1) → L) = insert x (letters w) := by
  ext a
  simp only [letters, mem_image, mem_univ, true_and, mem_insert]
  rw [Fin.exists_fin_succ]
  simp [eq_comm]

variable (B : L → A) (ok : Finset L → Prop)

open Classical in
lemma words_succ (n : ℕ) :
    words B ok (n+1) = ∑ x : L, ∑ w : Fin n → L,
      if ok (insert x (letters w)) then B x * word B n w else 0 := by
  unfold words
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => L)), Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun w _ => ?_
  simp [Fin.consEquiv, letters_cons, word]

def Lower (ok : Finset L → Prop) := ∀ s t, s ⊆ t → ok t → ok s

open Classical in
lemma split (down : Lower ok) (n : ℕ) :
    (∑ x, B x) * words B ok n = words B ok (n+1) + first B ok n := by
  rw [words_succ, first, words, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : ok (insert x (letters w))
  · simp [h, down _ _ (subset_insert _ _) h]
  · simp [h, mul_ite]

lemma stop_sum (down : Lower ok) (empty : ok ∅) (Q R : A)
    (comm : Commute Q R) (eq : Q * R * (∑ x, B x) = Q) (n : ℕ) :
    Q = R ^ n * Q * words B ok n +
      ∑ k ∈ range n, R ^ (k+1) * Q * first B ok k := by
  induction n with
  | zero => simp [words, word, letters, empty]
  | succ n ih =>
    have step : R ^ (n+1) * Q * (∑ x, B x) = R ^ n * Q := by
      rw [pow_succ, mul_assoc (R ^ n) R Q, comm.symm.eq, mul_assoc, eq]
    rw [sum_range_succ, add_comm (∑ k ∈ range n, _), ← add_assoc, ← mul_add, ← split B ok down,
      ← mul_assoc, step]
    exact ih

lemma subalphabet (s : Finset L) (n : ℕ) :
    words B (fun t => t ⊆ s) n = (∑ x ∈ s, B x) ^ n := by
  induction n with
  | zero => simp [words, word, letters]
  | succ n ih =>
    rw [words_succ, pow_succ', ← ih, ← sum_filter_of_ne (s := univ)
      (p := fun x => x ∈ s) (by intro x hx h; by_contra e; apply h; simp [insert_subset_iff, e])]
    simp only [filter_mem_eq_inter, univ_inter, sum_mul, words]
    refine sum_congr rfl fun x hx => ?_
    simp [mul_sum, insert_subset_iff, hx, mul_ite]

def mass (B : L → A) (s : Finset L) := words B (fun t => t = s)

lemma powers (s : Finset L) (n : ℕ) :
    ∑ t ∈ s.powerset, mass B t n = (∑ x ∈ s, B x) ^ n := by
  rw [← subalphabet]
  unfold mass words
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : letters w ⊆ s
  · rw [sum_eq_single_of_mem (letters w) (mem_powerset.mpr hw) (by
      intro t _ ne; simp [Ne.symm ne])]; simp [hw]
  · rw [sum_eq_zero (by
      intro t ht; simp [show letters w ≠ t from fun e => hw (e.symm ▸ mem_powerset.mp ht)])]
    simp [hw]

open Classical in
lemma exact_split (n : ℕ) :
    ∑ t ∈ univ.filter ok, mass B t n = words B ok n := by
  unfold mass words
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : ok (letters w)
  · rw [sum_eq_single_of_mem (letters w) (mem_filter.mpr ⟨mem_univ _, hw⟩) (by
      intro t _ ne; simp [Ne.symm ne])]; simp [hw]
  · rw [sum_eq_zero (by
      intro t ht; simp [show letters w ≠ t from fun e => hw (e.symm ▸ (mem_filter.mp ht).2)])]
    simp [hw]

variable [Fintype I] [DecidableEq I]

/-- One original answer per question, on the subtype of eligible letters. -/
def safe (site : L → I) (s : Finset L) := Set.InjOn site (s : Set L)

omit [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L] in
lemma safe_lower (site : L → I) : Lower (safe site) :=
  fun _ _ sub h => Set.InjOn.mono sub h

abbrev Pattern (I : Type*) (n : ℕ) := I × (I → Option (Fin n) × Option (Fin n))

theorem count (n : ℕ) : Fintype.card (Pattern I n) =
    Fintype.card I * (n+1)^(2 * Fintype.card I) := by
  simp [Pattern, pow_mul, sq]

def marks (site : L → I) {n : ℕ} (e : L × (Fin n → L)) : Pattern I n :=
  (site e.1, fun i =>
    let s := univ.filter fun k => site (e.2 k) = i
    if h : s.Nonempty then (some (s.min' h), some (s.max' h)) else (none, none))

open Classical in
def block (site : L → I) (n : ℕ) (P : Pattern I n) :=
  ∑ e : L × (Fin n → L) with marks site e = P,
    if safe site (letters e.2) ∧ ¬safe site (insert e.1 (letters e.2))
    then B e.1 * word B n e.2 else 0

theorem group (site : L → I) (n : ℕ) :
    first B (safe site) n = ∑ P : Pattern I n, block B site n P := by
  unfold block first
  rw [sum_fiberwise, Fintype.sum_prod_type]

section Limit
variable {D : Type*} [NormedRing D] [NormOneClass D] (U : L → D)

theorem exact_decay (down : Lower ok)
    (bound : ∀ s, ok s → ‖∑ x ∈ s, U x‖ ≤ 1) (Q R : D) (hr : ‖R‖ < 1)
    (s : Finset L) (hs : ok s) :
    Tendsto (fun n : ℕ => R^n * Q * mass U s n) atTop (𝓝 0) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have all : Tendsto (fun n : ℕ => R^n * Q * (∑ x ∈ s, U x)^n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg R) hr).mul_const ‖Q‖
      rw [zero_mul] at hz
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hz
      have hb := (norm_pow_le (∑ x ∈ s, U x) n).trans
        (pow_le_one₀ (norm_nonneg _) (bound s hs))
      refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hb).trans ?_)
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_pow_le _ _) (norm_nonneg _))
    have rest := tendsto_finsetSum (f := fun t (n : ℕ) => R^n * Q * mass U t n)
      (a := fun _ => 0) (s.powerset.erase s) (fun t ht => by
        obtain ⟨ne, sub⟩ := mem_erase.mp ht
        exact ih t (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp sub, ne⟩)
          (down _ _ (mem_powerset.mp sub) hs))
    have h := all.sub rest
    simp only [sum_const_zero, sub_zero, ← mul_sum, sum_erase_eq_sub (mem_powerset_self s),
      powers, sub_sub_cancel] at h
    exact h

open Classical in
theorem decay (down : Lower ok)
    (bound : ∀ s, ok s → ‖∑ x ∈ s, U x‖ ≤ 1) (Q R : D) (hr : ‖R‖ < 1) :
    Tendsto (fun n : ℕ => R^n * Q * words U ok n) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (f := fun s (n : ℕ) => R^n * Q * mass U s n)
    (a := fun _ => 0) (univ.filter ok) (fun s hs =>
      exact_decay ok U down bound Q R hr s (mem_filter.mp hs).2)
  simp only [sum_const_zero, ← mul_sum, exact_split] at h
  exact h
end Limit

open Spectral

/-- The continuous high part is the limit of the first-conflict blocks.
The alphabet may be empty. No commutation between letters is assumed. -/
theorem high_part {D : Type*} [CStarAlgebra D] [Nontrivial D]
    (site : L → I) (U : L → D)
    (bound : ∀ s, safe site s → ‖∑ x ∈ s, U x‖ ≤ 1)
    (self : IsSelfAdjoint (∑ x, U x)) {a : ℝ} (ha : 1 < a) :
    let T := ∑ x, U x
    let Q := excess a T
    let R := Spectral.inverse a T
    Tendsto (fun n : ℕ => ∑ k ∈ range n,
      R^(k+1) * Q * ∑ P : Pattern I k, block U site k P) atTop (𝓝 Q) := by
  intro T Q R
  have ha' : 0 < a := by linarith
  have hr : ‖R‖ < 1 := (inv_bound ha' T).trans_lt (inv_lt_one_of_one_lt₀ ha)
  have hc : Commute Q R := cfc_commute_cfc _ _ _
  have he : safe site ∅ := by simp [safe]
  have lim := tendsto_const_nhds (x := Q) (f := (atTop : Filter ℕ))
  have h := lim.sub (decay (safe site) U (safe_lower site) bound Q R hr)
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp_rw [← group]
  exact sub_eq_of_eq_add'
    (stop_sum U (safe site) (safe_lower site) he Q R hc (Spectral.stop ha' self) n)

end CHSH.Quantum.Shared.Stopping
