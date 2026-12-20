module

public import LeanSmallProblems.FairLabelLimit

/-! The positive part of the multiplicity minus two controls the
number of goods outside all private blocks. -/
@[expose] public section
namespace FairMany.PairBlock
open Set

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {C : Set G}
  {X : I × Bool → Set G} [Finite G] [Finite I]

def labelOf (D : I → PairBlock G k) (i : I) := (D i).z

noncomputable def multiplicity (D : I → PairBlock G k) (x : G) :=
  {i | labelOf D i = x}.ncard

def activeLabels (D : I → PairBlock G k) := {x | 3 ≤ multiplicity D x}

def activeRows (D : I → PairBlock G k) := labelOf D ⁻¹' activeLabels D

noncomputable def surplus (D : I → PairBlock G k) : ℕ := ∑ᶠ x, (multiplicity D x - 2)

omit [Finite G] in
lemma Supply.active_sub (s : Supply D C) : activeLabels D ⊆ C ∩ range (labelOf D) := by
  intro x t
  have h : 3 ≤ {i | labelOf D i = x}.ncard := t
  obtain ⟨i,rfl⟩ := (ncard_pos (toFinite _)).mp (show 0 < {i | labelOf D i = x}.ncard by omega)
  exact ⟨s.mark i,i,rfl⟩

omit [Finite G] [Finite I] in
lemma fiber_size [Fintype I] [DecidableEq G] (D : I → PairBlock G k) (x : G) :
    (Finset.univ.filter fun i ↦ labelOf D i = x).card = multiplicity D x := by
  rw [← ncard_coe_finset]
  simp [multiplicity]

lemma surplus_eq (D : I → PairBlock G k) :
    surplus D + 2 * (activeLabels D).ncard = (activeRows D).ncard := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite G
  let : DecidableEq G := Classical.typeDecidableEq G
  let T := (activeLabels D).toFinset
  have sum : surplus D = ∑ x ∈ T, (multiplicity D x - 2) := by
    rw [surplus,finsum_eq_sum_of_fintype]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ n
    exact Nat.sub_eq_zero_of_le (by
      have t : ¬ 3 ≤ multiplicity D x := fun h ↦ n (Set.mem_toFinset.mpr h)
      omega)
  have eq : ∑ x ∈ T, multiplicity D x = (activeRows D).ncard := by
    simp_rw [← fiber_size]
    rw [Finset.sum_card_fiberwise_eq_card_filter _ _ (labelOf D),← ncard_coe_finset]
    simp [activeRows,T]; rfl
  have c : 2 * (activeLabels D).ncard = ∑ _x ∈ T, 2 := by
    rw [Finset.sum_const,smul_eq_mul,mul_comm]
    simp [T,Set.toFinset_card,Nat.card_coe_set_eq,← Nat.card_eq_fintype_card]
  rw [sum,c,← Finset.sum_add_distrib,← eq]
  apply Finset.sum_congr rfl
  intro x m
  have h : 3 ≤ multiplicity D x := Set.mem_toFinset.mp m
  omega

theorem Supply.fiber_bound (s : Supply D C) (hk : 0 < k) (w : Weak D X)
    (x : G) (F : Finset I) (mem : ∀ i, i ∈ F ↔ labelOf D i = x) :
    ∑ i ∈ F, mass X i ≤ (∑ _i ∈ F, (4 * k + 3)) + 2 * k * (F.card - 2) := by
  classical
  by_cases h : ∀ i ∈ F, mass X i ≤ 4 * k + 3
  · exact (Finset.sum_le_sum h).trans (Nat.le_add_right _ _)
  push Not at h
  obtain ⟨b,bf,big⟩ := h
  obtain ⟨a,i,e,z⟩ := s.holder w big
  have af := (mem a).mpr (e.trans ((mem b).mp bf))
  have small := (s.release hk w z).1
  have n : b ≠ a := fun t ↦ big.not_ge (t ▸ small)
  have ba := Finset.mem_erase.mpr ⟨n,bf⟩
  have pair := (s.label_limit hk w z e.symm n).1
  have up := Finset.sum_le_sum (s := (F.erase a).erase b)
    (show ∀ j ∈ (F.erase a).erase b, mass X j ≤ 4 * k + 3 + 2 * k from fun j t ↦ by
      obtain ⟨ne,m⟩ := Finset.mem_erase.mp (Finset.mem_erase.mp t).2
      exact (s.label_limit hk w z (((mem j).mp m).trans ((mem a).mp af).symm) ne).2)
  have num : ((F.erase a).erase b).card = F.card - 2 := by
    rw [Finset.card_erase_of_mem ba,Finset.card_erase_of_mem af]; omega
  rw [Finset.sum_add_distrib,Finset.sum_const (b := 2 * k),smul_eq_mul,num,mul_comm _ (2 * k)] at up
  rw [← Finset.sum_erase_add _ _ af,← Finset.sum_erase_add F (fun _ ↦ 4 * k + 3) af,
    ← Finset.sum_erase_add _ _ ba,← Finset.sum_erase_add _ (fun _ ↦ 4 * k + 3) ba]
  omega

theorem Supply.label_bound (s : Supply D C) (hk : 0 < k) (w : Weak D X) :
    C.ncard ≤ 2 * k * surplus D := by
  classical
  let := Fintype.ofFinite G
  let : DecidableEq G := Classical.typeDecidableEq G
  let := Fintype.ofFinite I
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ ↦ s.fiber_bound hk w x
    (Finset.univ.filter fun i ↦ labelOf D i = x) (by simp))
  simp_rw [fiber_size] at h
  rw [Finset.sum_add_distrib,Finset.sum_fiberwise _ (labelOf D),
    Finset.sum_fiberwise _ (labelOf D),
    ← Finset.mul_sum,total w.1.1,eq_univ_of_forall (fun x ↦ mem_iUnion.mpr (w.1.2 x)),
    ncard_univ,s.goods,Finset.sum_const,smul_eq_mul,Finset.card_univ,
    ← Nat.card_eq_fintype_card] at h
  rw [surplus,finsum_eq_sum_of_fintype]
  exact Nat.le_of_add_le_add_left h

end FairMany.PairBlock
