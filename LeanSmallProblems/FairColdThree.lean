module

public import LeanSmallProblems.FairColdDemands
public import LeanSmallProblems.FairSurplus

/-! Three disjoint preferred pairs are a single feasible strict
profile. The omitted-person price bound rules this out for four
agents once the one-spare hypothesis is imposed. -/
@[expose] public section
namespace FairMany.Cold
open Set Growing Front Ceiling Margin Space

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y W : I → Set G} {i j p q : I} {S T D : Set I}
  {h b k s r : ℕ} {A B : Set G} {a : G}

lemma tickets {P : I → Set G → Prop} (t : Packing.Three P) :
    ∃ (T : Set I) (X : I → Set G), T.ncard = 3 ∧ Feasible X ∧ (∀ j ∈ T, P j (X j)) ∧
      ∀ j ∉ T, X j = ∅ := by
  classical
  obtain ⟨i,j,q,A,B,C,a,b,c,e,f,g,p,r,s⟩ := t
  let X (l) := if l = i then A else if l = j then B else if l = q then C else ∅
  let T := ({i,j,q} : Set I)
  have d : T.ncard = 3 := by
    unfold T
    rw [ncard_insert_of_notMem (by simp [e,f]),ncard_pair g]
  have find (l) (z) (v : z ∈ X l) :
      (l = i ∧ z ∈ A) ∨ (l = j ∧ z ∈ B) ∨ (l = q ∧ z ∈ C) := by
    by_cases h : l = i
    · exact Or.inl ⟨h,by simpa [X,h] using v⟩
    by_cases t : l = j
    · exact Or.inr (.inl ⟨t,by simpa [X,t,e.symm] using v⟩)
    by_cases u : l = q
    · exact Or.inr (.inr ⟨u,by simpa [X,u,f.symm,g.symm] using v⟩)
    simp [X,h,t,u] at v
  refine ⟨T,X,d,?_,?_,?_⟩
  · intro l m z u w
    rcases find _ _ u with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩ <;>
      rcases find _ _ w with ⟨rfl,v⟩|⟨rfl,v⟩|⟨rfl,v⟩
    · rfl
    · exact False.elim (disjoint_left.mp p h v)
    · exact False.elim (disjoint_left.mp r h v)
    · exact False.elim (disjoint_left.mp p v h)
    · rfl
    · exact False.elim (disjoint_left.mp s h v)
    · exact False.elim (disjoint_left.mp r v h)
    · exact False.elim (disjoint_left.mp s v h)
    · rfl
  · rintro l (rfl|rfl|rfl)
    · simpa [X] using a
    · simpa [X,e.symm] using b
    · simpa [X,f.symm,g.symm] using c
  intro l v
  simp only [T,mem_insert_iff,mem_singleton_iff,not_or] at v
  simp [X,v.1,v.2.1,v.2.2]

variable [Finite I] [Finite G]

lemma receipt (x : Feasible X) (s : ∀ j ∈ T, (X j).ncard = r)
    (a : ∀ j ∉ T, X j = ∅) :
    T.ncard * r + (Free X).ncard = Nat.card G := by
  classical
  let := Fintype.ofFinite I
  have f (j) : (X j).ncard = if j ∈ T then r else 0 := by
    split
    · exact s j ‹_›
    rw [a j ‹_›,ncard_empty]
  have d := Domain.total x
  simp only [f,← Finset.sum_filter,Finset.sum_const,smul_eq_mul] at d
  have e : Finset.univ.filter (fun j ↦ j ∈ T) = T.toFinset := by ext; simp
  rwa [e,← ncard_eq_toFinset_card'] at d

theorem strict_three (v : Packing.Three (Wanted u F k)) :
    ∃ (T : Set I) (X : I → Set G), T.ncard = 3 ∧ Domain.Witness (Domain.pay u F T) ∅ X ∧
      (∀ j ∈ T, Wanted u F k j (X j)) ∧
      Domain.gains u F T X = T ∧ 6 + (Free X).ncard = Nat.card G := by
  obtain ⟨T,X,d,x,g,o⟩ := tickets v
  refine ⟨T,X,d,⟨x,empty_subset _,fun j ↦ ⟨fun p ↦ (g j p).gain.le,o j⟩⟩,
    g,Subset.antisymm Domain.gains_sub (fun j w ↦ ⟨w,(g j w).gain⟩),?_⟩
  have := receipt x (fun j z ↦ (g j z).size) o
  rwa [d] at this

variable [Nonempty I]

theorem outside_three (hu : ∀ j, StrictMono (u j)) (hk : 0 < k)
    (b : Base u (fun _ ↦ k + 1) F) (l : Cap u F 1)
    (z : Nat.card G ≤ Nat.card I + 2 * k) (n : ¬ Solution u k) :
    5 ≤ k ∧ Nat.card I + k + 5 ≤ Nat.card G ∧
      ∃ (T : Set I) (X : I → Set G), T.ncard = 3 ∧ Domain.Witness (Domain.pay u F T) ∅ X ∧
        (∀ j ∈ T, Wanted u F k j (X j)) ∧ Domain.gains u F T X = T ∧
        6 + (Free X).ncard = Nat.card G ∧ 2 ≤ Tᶜ.ncard := by
  have w : 5 ≤ k := by
    by_contra! e
    exact n (twice_four hu hk (by omega) z)
  have m : Nat.card I + k + 5 ≤ Nat.card G := by
    by_contra! e
    exact n (rim_surplus (d := 4) hu hk (by omega) (by omega))
  obtain ⟨T,X,d,x,g,a,h⟩ := strict_three (triple hu w b l z n)
  refine ⟨w,m,T,X,d,x,g,a,h,?_⟩
  have e := ncard_add_ncard_compl T
  by_contra! c
  obtain ⟨i,sub⟩ := enough_people (S := ∅) rfl (empty_disjoint T) (by simp; omega)
  have t : Omit u F i X := by
    refine ⟨x.1,fun j p ↦ (x.2.2 j).1 ?_⟩
    by_contra r
    exact p (sub (show j ∈ (∅ ∪ T)ᶜ by simpa using r))
  have z' : 0 < Tᶜ.ncard := by
    by_contra! p
    have v : Meets u F X := by
      intro j
      apply (x.2.2 j).1
      by_contra d'
      have w := (ncard_pos (by toFinite_tac)).mpr (show Tᶜ.Nonempty from ⟨j,d'⟩)
      omega
    have := l _ x.1 v
    omega
  have r := (ncard_le_ncard (show Free X ⊆ pool X i from subset_union_right)).trans
    (limit l (b.cap i) t)
  omega

theorem four (hu : ∀ j, StrictMono (u j)) (hk : 0 < k)
    (b : Base u (fun _ ↦ k + 1) F) (l : Cap u F 1)
    (z : Nat.card G ≤ Nat.card I + 2 * k) (m : Nat.card I ≤ 4) :
    Solution u k := by
  by_contra n
  obtain ⟨_,_,T,_,d,_,_,_,_,g⟩ := outside_three hu hk b l z n
  have := ncard_add_ncard_compl T
  omega

end FairMany.Cold
