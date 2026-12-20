module

public import LeanSmallProblems.FairFlowTest
public import LeanSmallProblems.FairPoolSteps

/-! Replacing a common good by any other unit from the same supply. -/
@[expose] public section
namespace FairMany.Pool
open Set Function

variable {A G V : Type*} [LinearOrder V] {u : A → Set G → V}
  {P : A → Set G} {C : Set G} {q : A → ℕ} {X Y : A → Set G}

noncomputable def units (C : Set G) (q : A → ℕ) (i : A) (B : Set G) :=
  min (q i) (B ∩ C).ncard

/-- The common units are interchangeable. After saturation they may
still count towards the total bundle size. -/
def Substitutes (u : A → Set G → V) (P : A → Set G) (C : Set G) (q : A → ℕ) :=
  ∀ i B D, B ∩ P i ⊆ D → units C q i B ≤ units C q i D →
    B.ncard ≤ D.ncard → u i B ≤ u i D

variable [Fintype A] [Finite G]

noncomputable def demand (C : Set G) (q : A → ℕ) (Y : A → Set G) :=
  ∑ i, units C q i (Y i)

lemma supply_bound (f : Feasible X) : demand C q X ≤ C.ncard := by
  have h : Feasible (fun i ↦ X i ∩ C) := fun _ _ _ x y ↦ f x.1 y.1
  apply le_trans (b := ∑ i, (X i ∩ C).ncard)
  · exact Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
  rw [h.sum_sizes]
  exact ncard_le_ncard (iUnion_subset fun _ ↦ inter_subset_right)

lemma realize (r : Substitutes u P C q) (sep : ∀ i, Disjoint (P i) C)
    (p : Feasible (fun i ↦ Y i ∩ P i)) (c : demand C q Y ≤ C.ncard)
    (cap : Flow.cost Y ≤ Nat.card G) :
    ∃ Z, Feasible Z ∧ (∀ i, u i (Y i) ≤ u i (Z i)) ∧ Flow.cost Z = Flow.cost Y := by
  classical
  have empty : Feasible (fun _ : A ↦ (∅ : Set C)) := fun _ _ _ h ↦ False.elim h
  obtain ⟨R,f,_,count⟩ := empty.fill_sizes (fun i ↦ units C q i (Y i))
    (by simp) (by rw [Nat.card_coe_set_eq]; exact c)
  let B (i) := (Subtype.val '' R i : Set G)
  have size (i) : (B i).ncard = units C q i (Y i) := by
    rw [← count i]; exact ncard_image_of_injective _ Subtype.val_injective
  have inside (i) : B i ⊆ C := by rintro _ ⟨x,_,rfl⟩; exact x.property
  let W (i) := (Y i ∩ P i) ∪ B i
  have dis (i j) : Disjoint (Y i ∩ P i) (B j) :=
    (sep i).mono inter_subset_right (inside j)
  have ok : Feasible W := by
    intro i j x a b
    rcases a with a|a <;> rcases b with b|b
    · exact p a b
    · exact False.elim (disjoint_left.mp (dis i j) a b)
    · exact False.elim (disjoint_left.mp (dis j i) b a)
    obtain ⟨v,t,rfl⟩ := a
    obtain ⟨w,e,h⟩ := b
    exact f t ((Subtype.ext h : w = v) ▸ e)
  have lo (i) : (W i).ncard ≤ (Y i).ncard := by
    have h := ncard_le_ncard (union_subset
      (show Y i ∩ P i ⊆ Y i from inter_subset_left) (show Y i ∩ C ⊆ Y i from inter_subset_left))
    rw [ncard_union_eq ((sep i).mono inter_subset_right inter_subset_right)] at h
    unfold W
    rw [ncard_union_eq (dis i i),size]
    exact (Nat.add_le_add_left (min_le_right _ _) _).trans h
  obtain ⟨Z,z,s,n⟩ := ok.fill_sizes _ lo cap
  refine ⟨Z,z,fun i ↦ r i _ _ (subset_union_left.trans (s i)) ?_ (n i).ge,?_⟩
  · have h : B i ⊆ Z i ∩ C := subset_inter (subset_union_right.trans (s i)) (inside i)
    exact le_min (min_le_left _ _) ((size i).ge.trans (ncard_le_ncard h))
  exact Finset.sum_congr rfl fun i _ ↦ n i

lemma necessary (r : Substitutes u P C q) (sep : ∀ i, Disjoint (P i) C)
    (strict : ∀ i, StrictMono (u i)) (p : Partitioned X) (po : Efficient u X)
    (f : Feasible (fun i ↦ Y i ∩ P i)) (c : demand C q Y ≤ C.ncard)
    (w : ∀ i, u i (X i) ≤ u i (Y i)) : Flow.Stable u X Y := by
  rcases lt_or_ge (Flow.cost X) (Flow.cost Y) with lt|le
  · exact ⟨lt.le,fun e ↦ False.elim (lt.ne e)⟩
  obtain ⟨Z,z,b,n⟩ := realize r sep f c (le.trans_eq p.sum_sizes)
  have m : CoreMonotone u (fun _ ↦ univ) :=
    fun i _ _ h _ ↦ (strict i).monotone (by simpa using h)
  have t := Flow.necessary (Y := Z) p po m strict
    (fun _ _ _ a b ↦ z a.1 b.1) (fun i ↦ (w i).trans (b i))
  exact ⟨t.1.trans_eq n,fun e i ↦ (b i).trans (t.2 (e.trans n.symm) i)⟩

end FairMany.Pool
