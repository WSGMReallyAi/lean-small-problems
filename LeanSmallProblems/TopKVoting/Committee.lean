module

public import LeanSmallProblems.TopKVoting.World

/-! # Committees as alternatives and random dictatorship on informed voters -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Committee
open World

variable {n N q : ℕ} {V : Type} {x : Table V n} {y : Table V N}

/-- A minimum over q-element subsets of a maximum. The two clauses
also work when the q-th smallest distance has ties. -/
def OrderCost (x : Table V n) (U : Fin N → Finset (Fin n)) (q : ℕ) (y : Table V N) :=
  ∀ i a, (∃ S ⊆ U a, S.card = q ∧ ∀ b ∈ S, x i b ≤ y i a) ∧
    ∀ S ⊆ U a, S.card = q → ∃ b ∈ S, y i a ≤ x i b

theorem exists_cost (x : Table V n) (U : Fin N → Finset (Fin n))
    (hq : 0 < q) (hu : ∀ a, q ≤ (U a).card) : ∃ y, OrderCost x U q y := by
  classical
  have hs (a) : ((U a).powersetCard q).Nonempty := by
    obtain ⟨S,hsub,he⟩ := exists_subset_card_eq (hu a)
    exact ⟨S,mem_powersetCard.mpr ⟨hsub,he⟩⟩
  let peak (i : V) (S : Finset (Fin n)) :=
    if h : S.Nonempty then S.sup' h (x i) else 0
  refine ⟨fun i a => ((U a).powersetCard q).inf' (hs a) (peak i),fun i a => ?_⟩
  dsimp only
  constructor
  · obtain ⟨S,hS,he⟩ := exists_mem_eq_inf' (hs a) (peak i)
    obtain ⟨hu,hh⟩ := mem_powersetCard.mp hS
    have hn : S.Nonempty := card_pos.mp (by omega)
    refine ⟨S,hu,hh,fun b hb => ?_⟩
    rw [he]
    simp only [peak,dite_eq_left hn]
    exact le_sup' (x i) hb
  · intro S hsub he
    have hn : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨b,hb,hb'⟩ := exists_mem_eq_sup' hn (x i)
    refine ⟨b,hb,le_trans (inf'_le _ (mem_powersetCard.mpr ⟨hsub,he⟩)) ?_⟩
    simpa [peak,hn] using hb'.le

/-- Majority order statistics preserve all metric-table inequalities. -/
theorem majority {U : Fin N → Finset (Fin n)} (hx : Valid x)
    (h : OrderCost x U q y) (hu : ∀ a, (U a).card < 2 * q) : Valid y := by
  have common (i j : V) (a) : ∃ c, x i c ≤ y i a ∧ x j c ≤ y j a := by
    obtain ⟨S,hS,hs,hi⟩ := (h i a).1
    obtain ⟨T,hT,ht,hj⟩ := (h j a).1
    have hh := card_le_card (union_subset hS hT)
    have hp : 0 < (S ∩ T).card := by
      have := card_union_add_card_inter S T
      have := hu a
      omega
    obtain ⟨c,hc⟩ := card_pos.mp hp
    exact ⟨c,hi c (mem_inter.mp hc).1,hj c (mem_inter.mp hc).2⟩
  constructor
  · intro i a
    obtain ⟨c,hc,_⟩ := common i i a
    exact (hx.1 i c).trans hc
  intro i j a b
  obtain ⟨c,hc,hc'⟩ := common i j b
  obtain ⟨T,hT,ht,hj⟩ := (h j a).1
  obtain ⟨e,he,he'⟩ := (h i a).2 T hT ht
  linarith only [hc,hc',he',hj e he,hx.2 i j e c]

/-- Draw an informed voter proportionally to weight, and use her favorite.
The inequality is stated with the positive informed mass cleared. -/
theorem random [Fintype V] (hy : Valid y) (m : V → ℝ) (hm : ∀ i, 0 ≤ m i)
    (ht : ∑ i, m i = 1) (S : Finset V) (f : V → Fin N)
    (hf : ∀ i ∈ S, ∀ a, y i (f i) ≤ y i a) (a : Fin N) :
    ∑ i ∈ S, m i * ∑ j, m j * y j (f i) ≤
      ((∑ i ∈ S, m i) + 2) * ∑ j, m j * y j a := by
  let C := ∑ j, m j * y j a
  have each (i) (hi : i ∈ S) : ∑ j, m j * y j (f i) ≤ C + 2 * y i a := by
    calc
      _ ≤ ∑ j, m j * (y j a + 2 * y i a) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by
          linarith only [hy.2 j i (f i) a,hf i hi a]) (hm j)
      _ = _ := by simp only [C,mul_add,sum_add_distrib,← sum_mul,ht,one_mul]
  have hh : ∑ i ∈ S, m i * y i a ≤ C :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => mul_nonneg (hm i) (hy.1 _ _)
  calc
    _ ≤ ∑ i ∈ S, m i * (C + 2 * y i a) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (each i hi) (hm i)
    _ = (∑ i ∈ S, m i) * C + 2 * ∑ i ∈ S, m i * y i a := by
      simp only [mul_add,sum_add_distrib,← sum_mul]
      rw [mul_sum _ _ (2 : ℝ)]
      exact congrArg _ (sum_congr rfl fun i _ => mul_left_comm _ _ _)
    _ ≤ _ := by
      change _ ≤ (_ + 2) * C
      linarith

end TopKVoting.Committee
