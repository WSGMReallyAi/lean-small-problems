module

public import LeanSmallProblems.FairLabelRange

/-! Extremizing the common supply at a fixed number of pairs. -/
@[expose] public section
namespace FairMany.PairBlock
open Set

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {C : Set G} [Finite G] [Finite I]

theorem Supply.surplus_range (s : Supply D C) :
    Nat.card I ≤ surplus D + 2 * C.ncard ∧
    ((∀ x ∈ C, 2 ≤ multiplicity D x) → Nat.card I = surplus D + 2 * C.ncard) := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite G
  let : DecidableEq G := Classical.typeDecidableEq G
  let T := C.toFinset
  have total : ∑ x ∈ T, multiplicity D x = Nat.card I := by
    simp_rw [← fiber_size]
    rw [Finset.sum_card_fiberwise_eq_card_filter _ _ (labelOf D),
      Finset.filter_true_of_mem (fun i _ ↦ show labelOf D i ∈ T from
        Set.mem_toFinset.mpr (s.mark i)),
      Finset.card_univ,Nat.card_eq_fintype_card]
  have sum : surplus D = ∑ x ∈ T, (multiplicity D x - 2) := by
    rw [surplus,finsum_eq_sum_of_fintype]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ n
    have small : ¬ 3 ≤ multiplicity D x := fun h ↦ n (Set.mem_toFinset.mpr (s.active_sub h).1)
    omega
  have c : 2 * C.ncard = ∑ _x ∈ T, 2 := by
    rw [Finset.sum_const,smul_eq_mul,mul_comm,← ncard_eq_toFinset_card' C]
  rw [sum,c,← Finset.sum_add_distrib,← total]
  constructor
  · exact Finset.sum_le_sum fun _ _ ↦ by omega
  intro h
  exact Finset.sum_congr rfl fun i m ↦ (Nat.sub_add_cancel (h i (Set.mem_toFinset.mp m))).symm

theorem Supply.small_supply (s : Supply D C) (hk : 0 < k)
    (le : (4 * k + 1) * C.ncard ≤ 2 * k * Nat.card I) : ∃ X, Exact D X := by
  apply (s.label_exact_iff hk).mpr
  have h := le.trans (Nat.mul_le_mul_left _ s.surplus_range.1)
  nlinarith

theorem Supply.balanced_iff (s : Supply D C) (hk : 0 < k) (h : ∀ x ∈ C, 2 ≤ multiplicity D x) :
    (∃ X, Weak D X) ↔ (4 * k + 1) * C.ncard ≤ 2 * k * Nat.card I := by
  refine ⟨fun ⟨_,w⟩ ↦ ?_,fun le ↦ ?_⟩
  · rw [s.surplus_range.2 h]
    nlinarith [s.label_bound hk w]
  obtain ⟨X,t⟩ := s.small_supply hk le
  exact ⟨X,t.weak⟩

abbrev LabelRows (s t : ℕ) := (Fin s × Bool) ⊕ Fin t

def manyLabels {s : ℕ} (k t : ℕ) (z : Fin s) (i : LabelRows s t) :
    PairBlock (PoolStock (LabelRows s t) (Fin s) k) k :=
  poolCopies _ (Sum.elim Prod.fst (fun _ ↦ z) i) k i

theorem many_supply {s : ℕ} (k t : ℕ) (z : Fin s) :
    Supply (manyLabels k t z) (range Sum.inl) ∧
    ∀ x ∈ range Sum.inl, 2 ≤ multiplicity (manyLabels k t z) x := by
  classical
  have p := poolCopies_supply (LabelRows s t) z k
  constructor
  · exact ⟨fun i ↦ ⟨_,rfl⟩,p.sep,p.apart,p.cover⟩
  rintro _ ⟨x,rfl⟩
  let f (b : Bool) : LabelRows s t := .inl (x,b)
  have sub : range f ⊆ {i | labelOf (manyLabels k t z) i = Sum.inl x} := by
    rintro _ ⟨b,rfl⟩; rfl
  have h := ncard_le_ncard sub
  rw [ncard_range_of_injective (show Function.Injective f by
    intro i j e; simpa [f] using e),show Nat.card Bool = 2 by simp] at h
  exact h

end FairMany.PairBlock
