module

public import LeanSmallProblems.FairCloneRank

/-! Give each winner a different block, retain the specified original
goods of the others and fill all requested sizes simultaneously. -/
@[expose] public section
namespace FairMany.Clone
open Set Sum Reserve Function
variable {G H S I : Type} [Finite G] [Finite H] [Finite S] [Fintype I] {k n : ℕ}
  {F : Deck G H S k} {X : I → Set (G ⊕ H)} {b : I}

def winners (F : Deck G H S k) (b : I) (X : I → Set (G ⊕ H)) := {i | i ≠ b ∧ Wins F (X i)}

lemma base_le (A : Set (G ⊕ H)) : (base A).ncard ≤ A.ncard :=
  preimage_size inl_injective A

omit [Fintype I] in
lemma wins_le (F : Deck G H S k) (p : Feasible X) (b : I) : (winners F b X).ncard ≤ Nat.card S := by
  classical
  let W := winners F b X
  choose f t using fun i : W ↦ i.property.2
  have inj : Injective f := by
    intro i j e
    by_contra ne
    have a := t i
    rw [e] at a
    have d : Disjoint (F.block (f j) ∩ X i) (F.block (f j) ∩ X j) :=
      disjoint_left.mpr fun _ h l ↦ ne (Subtype.ext (p h.2 l.2))
    have n := ncard_le_ncard (union_subset (inter_subset_left (s := F.block (f j))
      (t := X i)) (inter_subset_left (t := X j)))
    rw [ncard_union_eq d] at n
    have lim := F.upper (f j)
    have := t j
    omega
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective f inj

theorem pack (F : Deck G H S k) {U : Set I} {R : I → Set G}
    {a : I} (ha : a ∈ U) (rooms : U.ncard ≤ Nat.card S) (r : Feasible R) (n : I → ℕ)
    (need : ∀ i ∈ U, k + 1 ≤ n i) (keep : ∀ i ∉ U, (R i).ncard ≤ n i)
    (total : ∑ i, n i ≤ Nat.card (G ⊕ H)) :
    ∃ Y : I → Set (G ⊕ H), Feasible Y ∧ (∀ i, (Y i).ncard = n i) ∧
      (∀ i ∈ U, Wins F (Y i) ∧ (i = a → 2*k+1 ≤ n i → Full F (Y i))) ∧
      ∀ i ∉ U, R i ⊆ base (Y i) := by
  classical
  obtain ⟨g⟩ : Nonempty (U ↪ S) := by
    let := Fintype.ofFinite S
    apply Function.Embedding.nonempty_of_card_le
    rwa [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  let f := g.trans (Equiv.swap (g ⟨a,ha⟩) F.first).toEmbedding
  have at_a (v : a ∈ U) : f ⟨a,v⟩ = F.first := by simp [f]
  let C (i : U) := F.block (f i) \ range inl
  have safe (i : U) : k+1 ≤ (C i).ncard := F.fresh _
  choose L sub size using fun i : U ↦ exists_subset_card_eq (s := C i)
    (show min (n i) (C i).ncard ≤ _ from min_le_right _ _)
  have mem {i : U} {x} (u : x ∈ L i) : x ∈ F.block (f i) := (sub i u).1
  let A i := if h : i ∈ U then L ⟨i,h⟩ else inl '' R i
  have dis : Feasible A := by
    intro i j x v w
    unfold A at v w
    split at v <;> rename_i a <;> split at w <;> rename_i c
    · exact congrArg Subtype.val (f.injective (F.dis (mem v) (mem w)))
    · obtain ⟨y,_,rfl⟩ := w
      exact False.elim ((sub _ v).2 ⟨y,rfl⟩)
    · obtain ⟨y,_,rfl⟩ := v
      exact False.elim ((sub _ w).2 ⟨y,rfl⟩)
    obtain ⟨y,u,rfl⟩ := v
    obtain ⟨z,t,e⟩ := w
    obtain rfl := inl_injective e
    exact r u t
  have lo (i) : (A i).ncard ≤ n i := by
    unfold A; split
    · rw [size]; exact min_le_left _ _
    rw [ncard_image_of_injective _ inl_injective]
    exact keep i ‹_›
  obtain ⟨Y,p,s,y⟩ := dis.fill_sizes n lo total
  refine ⟨Y,p,y,fun i h ↦ ?_,fun i h x u ↦ s i ?_⟩
  · have l : L ⟨i,h⟩ ⊆ Y i := by simpa [A,h] using s i
    constructor
    · refine ⟨f ⟨i,h⟩,lt_of_lt_of_le ?_
        (ncard_le_ncard (subset_inter ((sub ⟨i,h⟩).trans sdiff_subset) l))⟩
      rw [size]; exact lt_min (need i h) (safe _)
    rintro rfl t
    have c : C ⟨i,h⟩ = F.block F.first := by
      unfold C; rw [at_a]
      exact Subset.antisymm sdiff_subset fun _ m ↦ ⟨m,disjoint_left.mp F.clear m⟩
    have e := eq_of_subset_of_ncard_le (sub ⟨i,h⟩)
      (by rw [size,c,F.large]; simp [t])
    exact ⟨_,F.large,c.symm.subset.trans (e.symm.subset.trans l)⟩
  simp [A,h,u]

end FairMany.Clone
