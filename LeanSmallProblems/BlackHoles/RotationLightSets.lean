module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! # The comparison of two light-set complexes -/
@[expose] public section
namespace RotationLightSets
open Finset

variable {ι : Type*}

def lower (B : Finset ι → Prop) : Prop := ∀ ⦃s t⦄, s ⊆ t → B t → B s

theorem light_lower (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (q : ℝ) :
    lower (fun s => ∑ i ∈ s, a i < q) := by
  intro s t h ht
  exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => ha i)) ht

variable {R : Type*} [AddCommMonoid R]

/-- The top-dimensional boundary matrix after removing the forbidden facets. -/
def row (f : Finset ι → R) (t : Finset ι) : R := ∑ s ∈ t.powerset, f s

theorem diagonal (s : Finset ι) (f : Finset ι → R)
    (h : ∀ t, t ⊂ s → f t = 0) : row f s = f s := by
  unfold row
  apply sum_eq_single s
  · intro t ht hn
    exact h t ⟨mem_powerset.mp ht, fun he => hn (Subset.antisymm (mem_powerset.mp ht) he)⟩
  · simp

theorem kernel {B : Finset ι → Prop} (hb : lower B) (f : Finset ι → R) :
    (∀ t, B t → row f t = 0) ↔ ∀ t, B t → f t = 0 := by
  constructor
  · intro h t
    induction t using Finset.strongInductionOn with
    | _ t ih =>
      intro ht
      rw [← diagonal t f (fun s hs => ih s hs (hb hs.1 ht))]
      exact h t ht
  intro h t ht
  exact sum_eq_zero (fun s hs => h s (hb (mem_powerset.mp hs) ht))

theorem injective_iff [Nontrivial R] {A B : Finset ι → Prop} (hb : lower B) :
    (∀ f : Finset ι → R, (∀ s, ¬ A s → f s = 0) → (∀ s, B s → row f s = 0) →
       ∀ s, f s = 0) ↔ (∀ s, A s → B s) := by
  classical
  constructor
  · intro h t ht
    by_contra hn
    obtain ⟨a, ha⟩ := exists_ne (0 : R)
    let f (s : Finset ι) : R := if s = t then a else 0
    have he : ∀ s, ¬ A s → f s = 0 := by
      intro s hs
      exact ite_eq_right (fun hst : s = t => hs (hst.symm ▸ ht))
    have hf : ∀ s, B s → f s = 0 := by
      intro s hs
      exact ite_eq_right (fun hst : s = t => hn (hst ▸ hs))
    have hz := h f he ((kernel hb f).mpr hf) t
    simp [f, ha] at hz
  intro h f hf hr s
  by_cases ha : A s
  · exact (kernel hb f).mp hr s (h s ha)
  exact hf s ha

/-- The pivot test at a real summand. -/
theorem pivot {q s w : ℝ} :
    |2 * s - (q - w)| < w ↔ s < q / 2 ∧ q / 2 < s + w := by
  rw [abs_lt]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

theorem clip_moment (w x : ι → ℝ) (s : Finset ι)
    (h0 : ∑ i ∈ s, w i = 1) (h1 : ∑ i ∈ s, w i * x i = 0)
    (h2 : ∑ i ∈ s, w i * x i ^ 2 = 1) :
    ∑ i ∈ s, w i * ((x i + 1) * (x i - 1) ^ 2) = ∑ i ∈ s, w i * x i ^ 3 := by
  have he (i : ι) : w i * ((x i + 1) * (x i - 1) ^ 2) =
      w i * x i ^ 3 - w i * x i ^ 2 - w i * x i + w i := by ring
  simp_rw [he]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, h2, h1, h0]
  ring

theorem clip_tail {a b c : ℝ} (ha : 0 < a) (hb : 2 * a ^ 2 < b)
    (hc : b ^ 2 ≤ a * c) :
    0 < c - 3 * a * b + 2 * a ^ 3 := by
  have h : 0 < (b - a ^ 2) * (b - 2 * a ^ 2) :=
    mul_pos (by nlinarith) (by linarith)
  apply pos_of_mul_pos_right _ ha.le
  nlinarith

end RotationLightSets
