module

public import LeanSmallProblems.FairCloneSeed

/-! Construct blocks with a prescribed number of original goods in each. -/
@[expose] public section
namespace FairMany.Clone
open Set Sum Reserve Function
variable {G H S I : Type} {k n : ℕ}

noncomputable def Deck.reuse (F : Deck G H S k) (i : S) :=
  (F.block i ∩ range inl).ncard

variable [Finite G] [Finite H] [Fintype S]

lemma pieces (r : S → ℕ) (total : ∑ i, r i ≤ Nat.card G) :
    ∃ R : S → Set G, Feasible R ∧ ∀ i, (R i).ncard = r i := by
  have f : Feasible (fun _ : S ↦ (∅ : Set G)) := fun _ _ _ h ↦ False.elim h
  obtain ⟨R,p,_,t⟩ := f.fill_sizes r (by simp) total
  exact ⟨R,p,t⟩

theorem flexible_deck (a : S) (r t : S → ℕ) (zero : r a = 0) (full : t a = 2 * k + 1)
    (limit : ∀ i, r i + t i ≤ 2 * k + 1) (low : ∀ i, k + 1 ≤ t i)
    (stock : ∑ i, r i ≤ Nat.card G) (sum : ∑ i, t i = Nat.card H)
    (extra : Nat.card S * (2 * k) ≤ Nat.card H) :
    ∃ F : Deck G H S k, F.first = a ∧ F.reuse = r := by
  classical
  obtain ⟨R,u,rsize⟩ := pieces r stock
  obtain ⟨T,v,tsize⟩ := pieces t sum.le
  let L (i) : Set (G ⊕ H) := (inl '' R i) ∪ (inr '' T i)
  have size (i) : (L i).ncard = r i + t i := by
    have d : Disjoint (inl '' R i : Set (G ⊕ H)) (inr '' T i) := by
      rw [disjoint_left]; rintro _ ⟨x,h,rfl⟩; simp
    unfold L
    rw [ncard_union_eq d,ncard_image_of_injective _ inl_injective,
      ncard_image_of_injective _ inr_injective,rsize,tsize]
  refine ⟨⟨L,?_,?_,?_,a,?_,?_,?_,extra⟩,rfl,?_⟩
  · rintro i j (x|x) p q
    · exact u (i := i) (j := j) (x := x) (by simpa [L] using p) (by simpa [L] using q)
    exact v (i := i) (j := j) (x := x) (by simpa [L] using p) (by simpa [L] using q)
  · exact fun i ↦ (size i).trans_le (limit i)
  · intro i
    have sub : inr '' T i ⊆ L i \ range inl := by
      rintro _ ⟨x,h,rfl⟩; simp [L,h]
    apply le_trans _ (ncard_le_ncard sub)
    rw [ncard_image_of_injective _ inr_injective,tsize]
    exact low i
  · rw [size,zero,full,zero_add]
  · have e : R a = ∅ := (ncard_eq_zero (toFinite _)).mp ((rsize a).trans zero)
    rw [disjoint_right]; rintro _ ⟨x,rfl⟩; simp [L,e]
  · intro x
    have e : ⋃ i, T i = univ := eq_of_subset_of_ncard_le (subset_univ _) (by
      rw [ncard_univ,← v.sum_sizes]; simp_rw [tsize]; exact sum.ge)
    obtain ⟨i,h⟩ := mem_iUnion.mp (e.symm.subset (mem_univ x))
    exact ⟨i,.inr ⟨x,h,rfl⟩⟩
  funext i
  change (L i ∩ range inl).ncard = r i
  have e : L i ∩ range inl = inl '' R i := by
    ext x; cases x <;> simp [L]
  rw [e,ncard_image_of_injective _ inl_injective,rsize]

theorem make_deck (a : S) (r : S → ℕ) (zero : r a = 0) (limit : ∀ i, r i ≤ k)
    (stock : ∑ i, r i ≤ Nat.card G)
    (balance : Nat.card H + ∑ i, r i = Nat.card S * (2 * k + 1))
    (extra : Nat.card S * (2 * k) ≤ Nat.card H) : Nonempty (Deck G H S k) := by
  classical
  let t i := 2 * k + 1-r i
  have sum : ∑ i, t i = Nat.card H := by
    apply Nat.add_right_cancel (m := ∑ i, r i)
    rw [balance,← Finset.sum_add_distrib]
    have e (i) : t i + r i = 2 * k + 1 := Nat.sub_add_cancel (by have := limit i; omega)
    simp [e,Nat.card_eq_fintype_card]
  obtain ⟨F,_⟩ := flexible_deck (H := H) a r t zero (by simp [t,zero])
    (fun i ↦ by unfold t; have := limit i; omega)
    (fun i ↦ by unfold t; have := limit i; omega) stock sum extra
  exact ⟨F⟩

end FairMany.Clone
