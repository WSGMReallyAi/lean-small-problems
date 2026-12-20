module

public import LeanSmallProblems.FairAccessHall

/-! Local Pareto tests with person-specific acceptable sets. -/
@[expose] public section
namespace FairMany.Access
open Set Function

variable {A G V I : Type*} [LinearOrder V] {u : A → Set G → V}
  {P E : A → Set G} {q : A → ℕ} {X Y : A → Set G} {g : A → I}

noncomputable def need (E : A → Set G) (q : A → ℕ) (X : A → Set G) (i : A) :=
  min (q i) (X i ∩ E i).ncard

def Respects (u : A → Set G → V) (P E : A → Set G) (q : A → ℕ) :=
  ∀ i B D, B ∩ P i ⊆ D → min (q i) (B ∩ E i).ncard ≤ min (q i) (D ∩ E i).ncard →
    B.ncard ≤ D.ncard → u i B ≤ u i D

variable [Fintype A] [Finite G]

def Tests (u : A → Set G → V) (P E : A → Set G) (q : A → ℕ)
    (g : A → I) (X : A → Set G) (r : ℕ) :=
  ∀ (S : Finset I), S.card ≤ r → ∀ Y : A → Set G,
    (∀ i, g i ∉ S → Y i = X i) → Feasible (fun i ↦ Y i ∩ P i) →
    Hall E (need E q Y) → (∀ i, u i (X i) ≤ u i (Y i)) → Flow.Stable u X Y

omit [Fintype A] in
lemma of_feasible [Finite A] (f : Feasible X) : Hall E (need E q X) :=
  supports (B := fun i ↦ X i ∩ E i) (fun _ _ _ a b ↦ f a.1 b.1)
    (fun _ ↦ inter_subset_right) (fun _ ↦ min_le_right _ _)

theorem realize (r : Respects u P E q) (sep : ∀ i j, Disjoint (P i) (E j))
    (p : Feasible (fun i ↦ Y i ∩ P i)) (c : Hall E (need E q Y))
    (cap : Flow.cost Y ≤ Nat.card G) :
    ∃ Z, Feasible Z ∧ (∀ i, u i (Y i) ≤ u i (Z i)) ∧ ∀ i, (Z i).ncard = (Y i).ncard := by
  obtain ⟨B,f,inside,size⟩ := hall_iff.mp c
  let W (i) := (Y i ∩ P i) ∪ B i
  have dis (i j) : Disjoint (Y i ∩ P i) (B j) :=
    (sep i j).mono inter_subset_right (inside j)
  have ok : Feasible W := by
    intro i j x a b
    rcases a with a|a <;> rcases b with b|b
    · exact p a b
    · exact False.elim (disjoint_left.mp (dis i j) a b)
    · exact False.elim (disjoint_left.mp (dis j i) b a)
    exact f a b
  have lo (i) : (W i).ncard ≤ (Y i).ncard := by
    have h := ncard_le_ncard (union_subset
      (show Y i ∩ P i ⊆ Y i from inter_subset_left) (show Y i ∩ E i ⊆ Y i from inter_subset_left))
    rw [ncard_union_eq ((sep i i).mono inter_subset_right inter_subset_right)] at h
    unfold W
    rw [ncard_union_eq (dis i i),size]
    exact (Nat.add_le_add_left (min_le_right _ _) _).trans h
  obtain ⟨Z,z,s,n⟩ := ok.fill_sizes _ lo cap
  refine ⟨Z,z,fun i ↦ r i _ _ (subset_union_left.trans (s i)) ?_ (n i).ge,n⟩
  have h : B i ⊆ Z i ∩ E i := subset_inter (subset_union_right.trans (s i)) (inside i)
  exact le_min (min_le_left _ _) ((size i).ge.trans (ncard_le_ncard h))

theorem necessary (r : Respects u P E q) (sep : ∀ i j, Disjoint (P i) (E j))
    (strict : ∀ i, StrictMono (u i)) (p : Partitioned X) (po : Efficient u X) (n : ℕ) :
    Tests u P E q g X n := by
  intro _ _ Y _ f c w
  rcases lt_or_ge (Flow.cost X) (Flow.cost Y) with lt|le
  · exact ⟨lt.le,fun e ↦ False.elim (lt.ne e)⟩
  obtain ⟨Z,z,b,n⟩ := realize r sep f c (le.trans_eq p.sum_sizes)
  have m : CoreMonotone u (fun _ ↦ univ) :=
    fun i _ _ h _ ↦ (strict i).monotone (by simpa using h)
  have t := Flow.necessary (Y := Z) p po m strict
    (fun _ _ _ a b ↦ z a.1 b.1) (fun i ↦ (w i).trans (b i))
  have eq : Flow.cost Z = Flow.cost Y := Finset.sum_congr rfl fun i _ ↦ n i
  exact ⟨t.1.trans_eq eq,fun e i ↦ (b i).trans (t.2 (e.trans eq.symm) i)⟩

/-- Only goods approved in two different groups need to be counted. -/
theorem efficient_iff {C : Finset G} (sh : Flow.Shared E g C)
    (pr : Pool.Private P g) (p : Partitioned X)
    (r : Respects u P E q) (sep : ∀ i j, Disjoint (P i) (E j))
    (strict : ∀ i, StrictMono (u i)) :
    Efficient u X ↔ Tests u P E q g X (C.card + 1) := by
  refine ⟨fun po ↦ necessary r sep strict p po _,fun test Y y w ↦ ?_⟩
  have core : Flow.Shared (fun i ↦ P i ∪ E i) g C := by
    intro i j x a b h
    rcases a with a|a <;> rcases b with b|b
    · exact False.elim (h (pr a b))
    · exact False.elim (disjoint_left.mp (sep i j) a b)
    · exact False.elim (disjoint_left.mp (sep j i) b a)
    exact sh a b h
  have t : Flow.Tests u (fun i ↦ P i ∪ E i) g X (C.card + 1) := by
    intro S sz Z out f pay
    apply test S sz Z out _ _ pay
    · exact fun _ _ _ a b ↦ f ⟨a.1,.inl a.2⟩ ⟨b.1,.inl b.2⟩
    exact supports (B := fun i ↦ Z i ∩ E i)
      (fun _ _ _ a b ↦ f ⟨a.1,.inr a.2⟩ ⟨b.1,.inr b.2⟩)
      (fun _ ↦ inter_subset_right) (fun _ ↦ min_le_right _ _)
  have h := Flow.local_to_global core p.1 t y w
  have cap : Flow.cost Y ≤ Flow.cost X := by
    unfold Flow.cost
    rw [p.sum_sizes,y.sum_sizes,← ncard_univ]
    exact ncard_le_ncard (subset_univ _)
  exact h.2 (le_antisymm h.1 cap)

end FairMany.Access
