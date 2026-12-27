module

public import LeanSmallProblems.TopKVoting.SparseWitness

/-! # Prices for unavoidable predecessor costs

A meeting pair pays in at least one direction. A single nonempty
support pays its own price. Testing arbitrary nonnegative multipliers
also detects order obstructions invisible to the reserve inequalities.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseOrderCost
open SparseGreedy

variable {A V J : Type} [Fintype J]
  {S : A → Finset V} {P : A → Finset A} {k : V → A → ℕ}
  {w : V → ℝ} {x : A → ℝ} {h : ℝ}

open scoped Classical in
def both (S : A → Finset V) (x : A → ℝ) (u : J → A) (p : J → ℝ) (i j : J) :=
  if Disjoint (S (u i)) (S (u j)) then 0
  else if i = j then 2 * p i * x (u i) else min (p i * x (u j)) (p j * x (u i))

theorem lower (hk : History S P k) (hx : ∀ a, 0 ≤ x a) (hf : Fits S P w h x)
    (u : J → A) (hu : Function.Injective u) (hs : ∀ i, 0 < x (u i))
    (p : J → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∑ i, ∑ j, both S x u p i j) ≤
      2 * ∑ i, p i * ((∑ v ∈ S (u i), w v) - h) := by
  classical
  let z i j := p i * (if u j ∈ P (u i) then x (u j) else 0)
  have hz (i j) : 0 ≤ z i j := by
    unfold z
    split <;> simp [mul_nonneg (hp _) (hx _)]
  have hpair (i j) : both S x u p i j ≤ z i j + z j i := by
    unfold both
    split
    · exact add_nonneg (hz _ _) (hz _ _)
    next he =>
      obtain ⟨v,hvi,hvj⟩ := not_disjoint_iff.mp he
      split
      next hij =>
        subst j
        simp only [z,ite_eq_left (hk v _ _ hvi hvi le_rfl)]
        exact le_of_eq (by ring)
      rcases le_total (k v (u i)) (k v (u j)) with h₁|h₂
      · refine le_trans (min_le_right _ _) (le_add_of_nonneg_of_le (hz _ _) ?_)
        simp [z,hk v _ _ hvi hvj h₁]
      refine le_trans (min_le_left _ _) (le_add_of_le_of_nonneg ?_ (hz _ _))
      simp [z,hk v _ _ hvj hvi h₂]
  have hrow (i) : ∑ j, z i j ≤ p i * ((∑ v ∈ S (u i), w v) - h) := by
    simp only [z,← mul_sum,← sum_filter]
    apply mul_le_mul_of_nonneg_left _ (hp i)
    refine le_trans ?_ (le_sub_iff_add_le'.mpr (hf _ (hs i)))
    rw [← sum_image hu.injOn]
    apply sum_le_sum_of_subset_of_nonneg _ (fun a _ _ => hx a)
    exact image_subset_iff.mpr (fun j hj => (mem_filter.mp hj).2)
  have hh := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => hpair i j
  simp only [sum_add_distrib] at hh
  rw [sum_comm (f := fun i j => z j i),← two_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hrow i) (by norm_num))

end TopKVoting.SparseOrderCost
