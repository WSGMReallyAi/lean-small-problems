module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Alphabet extensions for probabilistic automatic complexity

Gill, arXiv:2402.13376v4, Definitions 1.1–1.3 and Conjecture 4.15.
A strict gap is expressed by comparing with each competing word.
-/

@[expose] public section
noncomputable section
namespace Gill
variable {A B : Type} {n : ℕ}

structure PFA (A : Type) (n : ℕ) where
  start : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ start i
  total : ∑ i, start i = 1
  P : A → Fin n → Fin n → ℝ
  pos : ∀ a i j, 0 ≤ P a i j
  row : ∀ a i, ∑ j, P a i j = 1
  accept : Fin n → ℝ
  binary : ∀ i, accept i = 0 ∨ accept i = 1

namespace PFA
variable (M : PFA A n)

def step (a : A) (p : Fin n → ℝ) (j : Fin n) := ∑ i, p i * M.P a i j

def run : List A → (Fin n → ℝ) → ℝ
  | [], p => ∑ i, p i * M.accept i
  | a :: w, p => run w (M.step a p)

def score (w : List A) := M.run w M.start

def Wins (w : List A) (δ : ℝ) :=
  ∀ v : List A, v.length = w.length → v ≠ w → M.score v < M.score w - δ

def pull (f : B → A) : PFA B n :=
  { M with P := fun b => M.P (f b), pos := fun b => M.pos (f b), row := fun b => M.row (f b) }

theorem run_pull (f : B → A) (w : List B) (p : Fin n → ℝ) :
    (M.pull f).run w p = M.run (w.map f) p := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => exact ih _

def mid (p q : Fin n → ℝ) := fun i => (p i + q i) / 2

theorem run_mid (w : List A) (p q : Fin n → ℝ) :
    M.run w (mid p q) = (M.run w p + M.run w q) / 2 := by
  have avg (r s t : Fin n → ℝ) : ∑ i, mid r s i * t i =
      ((∑ i, r i * t i) + ∑ i, s i * t i) / 2 := by
    rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by unfold mid; ring
  induction w generalizing p q with
  | nil => exact avg p q _
  | cons a w ih =>
    have eq : M.step a (mid p q) = mid (M.step a p) (M.step a q) :=
      funext fun j => avg p q (fun i => M.P a i j)
    rw [run, eq, ih]
    rfl

/-- Each extra letter independently mixes two distinct old letters. -/
def extend (a b : A) : PFA (A ⊕ B) n where
  start := M.start
  nonneg := M.nonneg
  total := M.total
  accept := M.accept
  binary := M.binary
  P := Sum.elim M.P (fun _ i => mid (M.P a i) (M.P b i))
  pos c i j := by
    cases c with
    | inl c => exact M.pos c i j
    | inr c => exact div_nonneg (add_nonneg (M.pos a i j) (M.pos b i j)) (by norm_num)
  row c i := by
    cases c with
    | inl c => exact M.row c i
    | inr c =>
      change ∑ j, (M.P a i j + M.P b i j) / 2 = 1
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, Finset.sum_add_distrib, M.row, M.row]
      norm_num

variable {M} {a b : A}

theorem run_old (w : List A) (p : Fin n → ℝ) :
    (M.extend (B := B) a b).run (w.map Sum.inl) p = M.run w p := by
  induction w generalizing p with
  | nil => rfl
  | cons c w ih => exact ih _

theorem run_new (c : B) (w : List (A ⊕ B)) (p : Fin n → ℝ) :
    (M.extend (B := B) a b).run (.inr c :: w) p =
      ((M.extend (B := B) a b).run w (M.step a p) +
        (M.extend (B := B) a b).run w (M.step b p)) / 2 := by
  have eq : (M.extend (B := B) a b).step (.inr c) p = mid (M.step a p) (M.step b p) := by
    funext j
    change ∑ i, p i * ((M.P a i j + M.P b i j) / 2) =
      ((∑ i, p i * M.P a i j) + ∑ i, p i * M.P b i j) / 2
    rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [run, eq, run_mid]

private theorem below (w : List (A ⊕ B)) (p : Fin n → ℝ) {r : ℝ}
    (h : ∀ v : List A, v.length = w.length → M.run v p < r) :
    (M.extend (B := B) a b).run w p < r := by
  induction w generalizing p with
  | nil => exact h [] rfl
  | cons c w ih =>
    have hc (d : A) : (M.extend (B := B) a b).run w (M.step d p) < r :=
      ih _ fun v hv => h (d :: v) (by simp [hv])
    cases c with
    | inl d => exact hc d
    | inr d => rw [run_new]; linarith [hc a, hc b]

private theorem half (hab : a ≠ b) (w : List (A ⊕ B)) (t : List A)
    (p : Fin n → ℝ) {δ r : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ v : List A, v.length = w.length → v ≠ t → M.run v p < r - δ)
    (ht : M.run t p = r) (hne : w ≠ t.map Sum.inl) (hl : w.length = t.length) :
    (M.extend (B := B) a b).run w p < r - δ / 2 := by
  induction w generalizing t p with
  | nil => cases t <;> simp_all
  | cons c w ih =>
    cases t with
    | nil => simp at hl
    | cons d t =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      have other (e : A) (he : e ≠ d) : (M.extend (B := B) a b).run w (M.step e p) < r - δ :=
        below w _ fun v hv => h (e :: v) (by simp [hv]) (by simp [he])
      cases c with
      | inl e =>
        by_cases he : e = d
        · subst e
          exact ih t (M.step d p) (fun v hv hn =>
            h (d :: v) (by simp [hv]) (by simp [hn])) ht
            (fun h' => hne (by simp [h'])) hl
        · exact (other e he).trans_le (by linarith)
      | inr e =>
        have weak (f : A) : (M.extend (B := B) a b).run w (M.step f p) ≤ r := by
          by_contra! hf
          refine (below (a := a) (b := b) (M := M) w (M.step f p)
            (r := (M.extend (B := B) a b).run w (M.step f p)) ?_).false
          intro v hv
          by_cases he : f :: v = d :: t
          · change M.run (f :: v) p < _
            rw [he, ht]
            exact hf
          · exact (h (f :: v) (by simp [hv]) he).trans (by linarith)
        rw [run_new]
        by_cases ha : a = d
        · exact (by linarith [weak a, other b (by exact fun h' => hab (ha.trans h'.symm))])
        · linarith [weak b, other a ha]

theorem extend_wins {t : List A} {δ : ℝ} (hab : a ≠ b) (hδ : 0 ≤ δ) (h : M.Wins t δ) :
    (M.extend (B := B) a b).Wins (t.map Sum.inl) (δ / 2) := by
  intro w hl hn
  rw [List.length_map] at hl
  unfold score
  rw [run_old]
  exact half hab w t M.start hδ (fun v hv => h v (hv.trans hl)) rfl hn hl

end PFA

/-- Feasibility at a given number of states, before minimizing. -/
def Can (n : ℕ) (w : List A) (δ : ℝ) := ∃ M : PFA A n, M.Wins w δ

variable {w : List A} {δ : ℝ}

theorem restrict (e : A ↪ B) (h : Can n (w.map e) δ) : Can n w δ := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M.pull e, fun v hl hn => ?_⟩
  simp only [PFA.score, PFA.run_pull]
  exact hM _ (by simp [hl]) (fun he => hn (List.map_injective_iff.mpr e.injective he))

theorem transfer [Nontrivial A] (e : A ↪ B) (hδ : 0 ≤ δ) (h : Can n w δ) :
    Can n (w.map e) (δ / 2) := by
  classical
  obtain ⟨M, hM⟩ := h
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  let f : B → A ⊕ B := fun y =>
    if h : ∃ x, e x = y then .inl h.choose else .inr y
  have inv (y : B) : Sum.elim e id (f y) = y := by
    dsimp [f]
    split
    · exact Exists.choose_spec ‹∃ x, e x = y›
    · rfl
  have fe : f ∘ e = Sum.inl := by
    funext x
    dsimp [f]
    split
    · exact congrArg Sum.inl (e.injective (Exists.choose_spec ‹∃ y, e y = e x›))
    · exact False.elim (by grind)
  have fi : Function.Injective f := Function.LeftInverse.injective inv
  refine ⟨(M.extend a b).pull f, fun v hl hn => ?_⟩
  simp only [PFA.score, PFA.run_pull, List.map_map, fe]
  refine PFA.extend_wins (B := B) hab hδ hM (v.map f) (by simp_all only [List.length_map]) ?_
  intro hv
  apply hn
  apply List.map_injective_iff.mpr fi
  rw [List.map_map, fe, hv]

/-- Gill’s arXiv v4 Conjecture 4.15, first clause for nontrivial alphabets. -/
theorem alphabet_independent [Nontrivial A] (e : A ↪ B) :
    Can n (w.map e) 0 ↔ Can n w 0 := by
  refine ⟨restrict e, fun h => ?_⟩
  simpa using transfer e (le_refl 0) h

end Gill
