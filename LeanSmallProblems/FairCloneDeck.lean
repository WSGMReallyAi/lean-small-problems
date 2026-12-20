module

public import LeanSmallProblems.FairCloneSeed

/-! Construct blocks with a prescribed number of original goods in each. -/
@[expose] public section
namespace FairMany.Clone
open Set Sum Reserve Function
variable {G H S I : Type} {k n : ℕ}

variable [Finite G] [Finite H] [Fintype S]

lemma pieces (r : S → ℕ) (total : ∑ i, r i ≤ Nat.card G) :
    ∃ R : S → Set G, Feasible R ∧ ∀ i, (R i).ncard = r i := by
  have f : Feasible (fun _ : S ↦ (∅ : Set G)) := fun _ _ _ h ↦ False.elim h
  obtain ⟨R,p,_,t⟩ := f.fill_sizes r (by simp) total
  exact ⟨R,p,t⟩

theorem make_deck (a : S) (r : S → ℕ) (zero : r a = 0) (limit : ∀ i, r i ≤ k)
    (stock : ∑ i, r i ≤ Nat.card G)
    (balance : Nat.card H + ∑ i, r i = Nat.card S * (2 * k + 1))
    (extra : Nat.card S * (2 * k) ≤ Nat.card H) : Nonempty (Deck G H S k) := by
  classical
  obtain ⟨R,u,rsize⟩ := pieces r stock
  let t i := 2*k+1-r i
  have sum : ∑ i, t i = Nat.card H := by
    apply Nat.add_right_cancel (m := ∑ i, r i)
    rw [balance,← Finset.sum_add_distrib]
    have e (i) : t i + r i = 2*k+1 := Nat.sub_add_cancel (by have := limit i; omega)
    simp [e,Nat.card_eq_fintype_card]
  obtain ⟨T,v,tsize⟩ := pieces t sum.le
  let L (i) : Set (G ⊕ H) := (inl '' R i) ∪ (inr '' T i)
  refine ⟨⟨L,?_,?_,?_,a,?_,?_,extra⟩⟩
  · rintro i j (x|x) p q
    · exact u (i := i) (j := j) (x := x) (by simpa [L] using p) (by simpa [L] using q)
    exact v (i := i) (j := j) (x := x) (by simpa [L] using p) (by simpa [L] using q)
  · intro i
    have d : Disjoint (inl '' R i : Set (G ⊕ H)) (inr '' T i) := by
      rw [disjoint_left]; rintro _ ⟨x,h,rfl⟩; simp
    unfold L
    rw [ncard_union_eq d,ncard_image_of_injective _ inl_injective,
      ncard_image_of_injective _ inr_injective,rsize,tsize]
    unfold t; have := limit i; omega
  · intro i
    have sub : inr '' T i ⊆ L i \ range inl := by
      rintro _ ⟨x,h,rfl⟩; simp [L,h]
    apply le_trans _ (ncard_le_ncard sub)
    rw [ncard_image_of_injective _ inr_injective,tsize]
    unfold t; have := limit i; omega
  · have e : R a = ∅ := (ncard_eq_zero (toFinite _)).mp ((rsize a).trans zero)
    rw [disjoint_right]; rintro _ ⟨x,rfl⟩; simp [L,e]
  intro x
  have e : ⋃ i, T i = univ := eq_of_subset_of_ncard_le (subset_univ _) (by
    rw [ncard_univ,← v.sum_sizes]; simp_rw [tsize]; exact sum.ge)
  obtain ⟨i,h⟩ := mem_iUnion.mp (e.symm.subset (mem_univ x))
  exact ⟨i,.inr ⟨x,h,rfl⟩⟩

end FairMany.Clone
