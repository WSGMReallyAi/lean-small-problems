module

public import LeanSmallProblems.TopKVoting.SparseFine

/-! # Direct and relay feasibility using integer heights alone

A single budget label suffices here. Column and voter heights need not
be integral in the original optimization. Simultaneous approximation
from opposite sides preserves even the comparisons between columns.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseHeights
open SparseBlock SparseBatch SparseCoalitions SparseFine SparseOffers

variable (B : Block) (r : Bool) (s : B.A) (w : B.V → ℝ) (g : B.A → ℝ) (κ : ℝ)

structure Row (d : ℝ) (X : B.A → ℝ) (I : B.V → ℝ) : Prop where
  d0 : 0 ≤ d
  x0 : ∀ a, 0 ≤ X a
  i0 : ∀ i, 0 ≤ I i
  listed : ∀ i a, 0 < B.key i a → X a ≤ I i + if B.key i a < B.key i s then d else 0
  relay : r = true → ∀ i a b, 0 < B.key i a → B.key i b ≤ B.key i a → X a ≤ I i + X b

def All := ∀ d X I, Row B r s d X I → dot g X ≤ dot w I + κ * d

theorem flow (hw : ∀ i, 0 ≤ w i) (hk : 0 ≤ κ) :
    (∃ f, Flow B r {s} w g (fun _ => κ) f) ↔ All B r s w g κ := by
  classical
  rw [flow_iff _ _ _ _ _ _ hw]
  constructor
  · intro hf d X I h
    have hp (a) : 0 ≤ (Pi.single s d : B.A → ℝ) a := by
      simp only [Pi.single_apply]
      split <;> [exact h.d0; exact le_rfl]
    have h' := hf X (Pi.single s d) h.x0 hp I (by
      rw [score_le]
      simp only [sum_singleton,Pi.single_eq_same,sub_le_iff_le_add]
      exact ⟨h.i0,h.listed,h.relay⟩)
    simpa [dot,Pi.single_apply] using h'
  intro h X p hx hp I hi
  rw [score_le] at hi
  simp only [sum_singleton,sub_le_iff_le_add] at hi
  exact (h (p s) X I ⟨hp s,hx,hi.1,hi.2.1,hi.2.2⟩).trans
    (add_le_add le_rfl (single_le_sum (f := fun a => κ * p a)
      (fun a _ => mul_nonneg hk (hp a)) (mem_univ s)))

def Whole := ∀ (d : ℕ) (X : B.A → ℕ) (I : B.V → ℕ),
  Row B r s d (fun a => X a) (fun i => I i) →
    dot g (fun a => X a) ≤ dot w (fun i => I i) + κ*d

variable {B r s w g κ} {d : ℝ} {X : B.A → ℝ} {I : B.V → ℝ}

lemma rounded (h : Row B r s d X I) {z : ℝ} (hz : 0 ≤ z) :
    Row B r s (⌊z*d⌋₊ + 1 : ℕ)
      (fun a => ⌊z*X a⌋₊) (fun i => (⌊z*I i⌋₊ + 1 : ℕ)) := by
  refine ⟨by positivity,fun _ => by positivity,fun _ => by positivity,?_,?_⟩
  · intro i a ha
    have he := mul_le_mul_of_nonneg_left (h.listed i a ha) hz
    have hh := Nat.floor_le (mul_nonneg hz (h.x0 a))
    have hi := Nat.lt_floor_add_one (z * I i)
    have hd := Nat.lt_floor_add_one (z * d)
    push_cast
    by_cases hlt : B.key i a < B.key i s <;> simp only [hlt,↓reduceIte] at he ⊢ <;> linarith
  intro hr i a b ha hb
  have he := mul_le_mul_of_nonneg_left (h.relay hr i a b ha hb) hz
  have hh := Nat.floor_le (mul_nonneg hz (h.x0 a))
  have hi := Nat.lt_floor_add_one (z * I i)
  have hd := Nat.lt_floor_add_one (z * X b)
  have hh' : (⌊z*X a⌋₊ : ℝ) < ((⌊z*I i⌋₊ + 1 + ⌊z*X b⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hn : ⌊z*X a⌋₊ < ⌊z*I i⌋₊ + 1 + ⌊z*X b⌋₊ + 1 := by exact_mod_cast hh'
  exact_mod_cast Nat.le_of_lt_succ hn

lemma scaled {J : Type} [Fintype J] {u : J → ℝ} (hu : ∀ j, 0 ≤ u j)
    (x : J → ℝ) (z : ℝ) :
    z * dot u x ≤ dot u (fun j => ⌊z*x j⌋₊) + ∑ j, u j := by
  simp only [dot,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have he := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (z * x j)).le (hu j)
  linarith only [he]

lemma cost {J : Type} [Fintype J] {u x : J → ℝ} (hu : ∀ j, 0 ≤ u j)
    (hx : ∀ j, 0 ≤ x j) {z : ℝ} (hz : 0 ≤ z) :
    dot u (fun j => (⌊z*x j⌋₊ + 1 : ℕ)) ≤ z * dot u x + ∑ j, u j := by
  simp only [dot,mul_sum,← sum_add_distrib,Nat.cast_add,Nat.cast_one]
  refine sum_le_sum fun j _ => ?_
  have he := mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hz (hx j))) (hu j)
  linarith only [he]

theorem integral (hw : ∀ i, 0 ≤ w i) (hg : ∀ a, 0 ≤ g a) (hk : 0 ≤ κ) :
    All B r s w g κ ↔ Whole B r s w g κ := by
  refine ⟨fun h _ _ _ hr => h _ _ _ hr,?_⟩
  intro h d X I hr
  by_contra! hbad
  have he := sub_pos.mpr hbad
  obtain ⟨z,hz⟩ := exists_nat_gt (((∑ i, w i) + (∑ a, g a) + κ) /
    (dot g X - (dot w I + κ*d)))
  have hz0 : 0 ≤ (z : ℝ) := by positivity
  have h1 := h _ (fun a => ⌊z*X a⌋₊) (fun i => ⌊z*I i⌋₊ + 1) (rounded hr hz0)
  have h2 := scaled hg X z
  have h3 := cost hw hr.i0 hz0
  have h4 := mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hz0 hr.d0)) hk
  rw [div_lt_iff₀ he] at hz
  simp only [Nat.cast_add,Nat.cast_one] at h1 h3
  linarith only [hz,h1,h2,h3,h4]

theorem integer_iff (hw : ∀ i, 0 ≤ w i) (hg : ∀ a, 0 ≤ g a) (hk : 0 ≤ κ) :
    (∃ f, Flow B r {s} w g (fun _ => κ) f) ↔ Whole B r s w g κ :=
  (flow B r s w g κ hw hk).trans (integral hw hg hk)

end TopKVoting.SparseHeights
