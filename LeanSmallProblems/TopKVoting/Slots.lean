module

public import LeanSmallProblems.TopKVoting.Second
public import LeanSmallProblems.TopKVoting.Committee

/-! # Loss comparisons on arbitrary ballot slots and committee cost charging -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Slots
open Ballots Paper TwoOmissions Biased Mixed Committee World

variable {k l n : ℕ}

def early (b : Report k n) (i : Fin k) (a : Fin n) := ∃ j < i, b j = a

lemma tail (b : Report k n) (i : Fin k) (a : Fin n) (h : ¬ early b i a) :
    b i = a ∨ Above b (b i) a := by
  by_cases ha : b i = a
  · exact Or.inl ha
  refine Or.inr ⟨i,rfl,?_⟩
  by_cases he : ∃ j, b j = a
  · obtain ⟨j,hj⟩ := he
    exact Or.inl ⟨j,hj,lt_of_le_of_ne (not_lt.mp fun hh => h ⟨j,hh,hj⟩)
      (fun he => ha (he ▸ hj))⟩
  exact Or.inr he

/-- This includes the second-place inequality and also works across lengths. -/
theorem disjoint (b : Report k n) (i : Fin k) (c : Report l n) (j : Fin l)
    (h : ∀ a, early c j a → ¬ early b i a) (h' : ¬ early c j (b i)) (x : Attack n) :
    suffix b x.val (b i) + suffix c x.val (c j) ≤ x.val (b i) := by
  obtain ⟨o,ho⟩ := x.property.2
  by_cases he : early c j o
  · have hu := suffix_le (x := x.val) (tail b i o (h o he))
    have hv := suffix_le (x := x.val) (tail c j (b i) h')
    linarith
  have hu := suffix_le (x := x.val) (tail c j o he)
  have hv : suffix b x.val (b i) ≤ x.val (b i) := suffix_le (Or.inl rfl)
  linarith

lemma gain {s r a : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (ha : 0 ≤ a) :
    min (a/2) s ≤ a*r + max 0 (1-2*r)*s := by
  rcases le_total (1/2 : ℝ) r with h|h
  · apply (min_le_left _ _).trans
    nlinarith [mul_nonneg (le_max_left 0 (1-2*r)) hs]
  rw [max_eq_right (by linarith : 0 ≤ 1-2*r)]
  rcases le_total (a/2) s with he|he
  · apply (min_le_left _ _).trans
    nlinarith
  apply (min_le_right _ _).trans
  nlinarith

variable {V : Type} {N q : ℕ} {x : Table V n} {y : Table V N}

theorem overlap {U : Fin N → Finset (Fin n)} (hx : Valid x)
    (h : OrderCost x U q y) {a o : Fin N} {i j : V} {T : Finset (Fin n)}
    (ht : T ⊆ U a) (hq : T.card = q) (hj : ∀ e ∈ T, x j e ≤ y j o)
    (hc : ∃ c ∈ T, x i c ≤ y i o) : y i a ≤ y i o + 2*y j o := by
  obtain ⟨c,hc,hi⟩ := hc
  obtain ⟨e,he,he'⟩ := (h i a).2 T ht hq
  linarith only [he',hi,hj c hc,hj e he,hx.2 i j e c]

theorem charge [Fintype V] (m u v : V → ℝ) (hm : ∀ i, 0 ≤ m i) (hv : ∀ i, 0 ≤ v i)
    (h : ∀ i, ∃ j, m i ≤ m j ∧ u i ≤ v i + 2 * v j) :
    ∑ i, m i * u i ≤ (1+2*(Fintype.card V:ℝ)) * ∑ i, m i * v i := by
  let C := ∑ i, m i * v i
  have he (i : V) : m i * u i ≤ m i * v i + 2*C := by
    obtain ⟨j,hj,hij⟩ := h i
    have hh : m j * v j ≤ C :=
      single_le_sum (f := fun a => m a * v a) (fun a _ => mul_nonneg (hm a) (hv a))
        (mem_univ j)
    linarith only [hh,mul_le_mul_of_nonneg_right hj (hv j),mul_le_mul_of_nonneg_left hij (hm i)]
  apply (sum_le_sum (s := univ) (fun i _ => he i)).trans
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,C]
  exact le_of_eq (by ring)

end TopKVoting.Slots
