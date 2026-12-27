module

public import LeanSmallProblems.TopKVoting.SparsePairUnion

/-! # Varying the voter reserve across tests of the same demands

A fractional mixture may cover a name with several weighted tests.
No nesting or relation between the reserves is required.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseWitness
open SparseGreedy SparseRegions SparsePairUnion

variable {A V J K : Type} [Fintype A] [Fintype V] [Fintype J] [Fintype K]
  {S : A → Finset V} {P : A → Finset A} {k : V → A → ℕ}
  {w : V → ℝ} {x : A → ℝ} {h : ℝ}

def hit (r : V → ℝ) (h : ℝ) (s : Finset V) : ℝ := if (∑ i ∈ s, r i) ≤ h then 1 else 0
def bill (w r : V → ℝ) := (∑ i, w i) - (∑ i, r i)

open scoped Classical in
def feature (U s : Finset V) : ℝ := if Disjoint s U then 1 else 0

theorem one (hk : History S P k) (hx : ∀ a, 0 ≤ x a) (hf : Fits S P w h x)
    (hh : 0 < h) (r : V → ℝ) (hr : ∀ i, r i ≤ w i) :
    (∑ a, x a * hit r h (S a)) ≤ bill w r := by
  have hy (a) : 0 ≤ x a * hit r h (S a) ∧ x a * hit r h (S a) ≤ x a := by
    unfold hit
    split <;> simp [hx a]
  have hc (a) (ha : 0 < x a * hit r h (S a)) : ∑ i ∈ S a, r i ≤ h := by
    by_contra he
    simp [hit,he] at ha
  unfold bill
  linarith only [SparseReserve.subset_bound hk hf hh r hr _ hy hc]

omit [Fintype V] in
lemma transpose (x : A → ℝ) (p : J → ℝ) (M : J → A → ℝ) :
    ∑ a, x a * ∑ j, p j * M j a = ∑ j, p j * ∑ a, x a * M j a := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => by ring

omit [Fintype V] in
lemma price (S : A → Finset V) (x : A → ℝ) (U : J → Finset V) (p : J → ℝ) :
    ∑ a, x a * ∑ j, p j * feature (U j) (S a) = ∑ j, p j * avoid S x (U j) := by
  rw [transpose x p (fun j a => feature (U j) (S a))]
  simp [feature,avoid,mul_ite]

theorem mixture (hk : History S P k) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) (U : J → Finset V) (p : J → ℝ)
    (r : K → V → ℝ) (z : K → ℝ) (hr : ∀ l i, r l i ≤ w i) (hz : ∀ l, 0 ≤ z l)
    (hc : ∀ a, 0 < x a →
      (∑ j, p j * feature (U j) (S a)) ≤ ∑ l, z l * hit (r l) h (S a)) :
    (∑ j, p j * avoid S x (U j)) ≤ ∑ l, z l * bill w (r l) := by
  rw [← price]
  refine le_trans (b := ∑ a, x a * ∑ l, z l * hit (r l) h (S a)) ?_ ?_
  · refine sum_le_sum fun a _ => ?_
    rcases (hx a).eq_or_lt with he|he
    · simp [← he]
    exact mul_le_mul_of_nonneg_left (hc a he) he.le
  rw [transpose x z (fun l a => hit (r l) h (S a))]
  exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (one hk hx hf hh (r l) (hr l)) (hz l)

theorem heavy (hk : History S P k) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) (u : J → A) (p : J → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hn : 0 < ∑ j, p j)
    (hu : ∀ j, Heavy S w x h (u j))
    (r : K → V → ℝ) (z : K → ℝ) (hr : ∀ l i, r l i ≤ w i) (hz : ∀ l, 0 ≤ z l)
    (hc : ∀ a, 0 < x a →
      (∑ j, p j * feature (S (u j)) (S a)) ≤ ∑ l, z l * hit (r l) h (S a)) :
    (∑ j, p j) * SparseDescent.slope h (∑ i, w i) < 2 * ∑ l, z l * bill w (r l) := by
  have he : ∃ j, 0 < p j := by
    by_contra! hf'
    exact hn.not_ge (sum_nonpos fun j _ => hf' j)
  obtain ⟨j,hj⟩ := he
  have hm := mixture hk hx hf hh (fun j => S (u j)) p r z hr hz hc
  change (∑ j, p j * away S x (u j)) ≤ _ at hm
  have hb := sum_lt_sum (s:=univ)
    (fun j _ => mul_le_mul_of_nonneg_left (hu j).2.le (hp j))
    ⟨j,mem_univ _,mul_lt_mul_of_pos_left (hu j).2 hj⟩
  simp only [mul_left_comm _ (2:ℝ),← sum_mul,← mul_sum] at hb
  exact hb.trans_le (mul_le_mul_of_nonneg_left hm (by norm_num))

end TopKVoting.SparseWitness
