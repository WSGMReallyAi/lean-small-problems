module

public import LeanSmallProblems.FairColdMatch
public import LeanSmallProblems.FairDomainLocal

/-! One maximum reserve certifies both levels for every protected
subset and every sublist of the strict beneficiaries outside i. -/
@[expose] public section
namespace FairMany.Cold
open Set Growing Front Ceiling Margin Space

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y W : I → Set G} {i j p q : I} {S T D : Set I}
  {h b k s r : ℕ} {A B : Set G} {a : G}

open Domain

variable {Z : Set G}

lemma Omit.erase (x : Omit u F i X) :
    ∃ Y, Witness (pay u F (univ \ {i})) (pool X i) Y ∧
      (∀ j, j ≠ i → Y j = X j) := by
  obtain ⟨Y,y,e,t,_⟩ := Ceiling.put (A := ∅) x.1 (empty_subset _)
  have f : pool X i ⊆ Free Y := by
    intro a v j w
    by_cases n : j = i
    · rw [n,e] at w
      exact w
    rw [t j n] at w
    exact v.elim (fun g ↦ n (x.1 w g)) (fun g ↦ g j w)
  refine ⟨Y,⟨y,f,fun j ↦ ⟨fun g ↦ ?_,fun g ↦ ?_⟩⟩,t⟩
  · rw [t j g.2]
    exact x.2 j g.2
  · have a : j = i := by simpa using g
    exact a ▸ e

lemma Omit.of_witness (x : Witness (pay u F (univ \ {i})) Z X) : Omit u F i X :=
  ⟨x.1,fun j g ↦ (x.2.2 j).1 ⟨mem_univ _,g⟩⟩

lemma Omit.available (x : Omit u F i X) (g : A ⊆ pool X i) :
    Ceiling.Available u F i A := by
  obtain ⟨Y,y,e,t,_⟩ := Ceiling.put x.1 g
  exact ⟨Y,y,e.ge,fun j n ↦ by rw [t j n]; exact x.2 j n⟩

variable [Finite G]

lemma Omit.keep (x : Omit u F i X) (c : Enough u F i b)
    (a : Z ⊆ pool X i) (d : b + Z.ncard ≤ (pool X i).ncard) :
    ∃ Y, Feasible Y ∧ Meets u F Y ∧ (∀ j, j ≠ i → Y j = X j) ∧
      Z ⊆ Free Y ∧ (pool X i).ncard ≤ b + (Free Y).ncard := by
  have := ncard_sdiff_add_ncard_of_subset a
  obtain ⟨A,g,e⟩ := exists_subset_card_eq (show b ≤ (pool X i \ Z).ncard by omega)
  have w := g.trans sdiff_subset
  obtain ⟨Y,y,m,_,t,f,z⟩ := Space.put x.1 w x.2 (c _ e (x.available w))
  refine ⟨Y,y,m,t,fun _ v ↦ f ⟨a v,fun p ↦ (g p).2 v⟩,?_⟩
  unfold pool
  rw [ncard_union_eq (vacant X i),← e]
  exact z

theorem profile (l : Cap u F h) (c : Enough u F i b)
    (x : Omit u F i X) (d : b + h ≤ (pool X i).ncard)
    (t : T ⊆ gains u F (univ \ {i}) X) (a : Z ⊆ pool X i) (e : Z.ncard ≤ h) :
    L u F (univ \ {i}) T Z (b + h) ∧ L u F univ T Z h := by
  obtain ⟨Y,y,o⟩ := x.erase
  obtain ⟨W,w,m,p,f,z⟩ := x.keep c a (by omega)
  constructor
  · refine ⟨can_iff.mpr ⟨Y,⟨y.1,a.trans y.2.1,y.2.2⟩,?_,
      d.trans (ncard_le_ncard y.2.1)⟩,?_⟩
    · intro j v
      exact ⟨(t v).1,by rw [o j (t v).1.2]; exact (t v).2⟩
    intro r g
    obtain ⟨Q,q,_,s⟩ := can_iff.mp g
    exact s.trans ((ncard_le_ncard subset_union_right).trans
      (limit l c (Omit.of_witness q)))
  refine ⟨can_iff.mpr ⟨W,⟨w,f,(all_pay.mpr ⟨w,m⟩).2.2⟩,?_,by omega⟩,?_⟩
  · intro j v
    exact ⟨mem_univ _,by rw [p j (t v).1.2]; exact (t v).2⟩
  intro r g
  obtain ⟨Q,q,_,s⟩ := can_iff.mp g
  exact s.trans (l Q q.1 (fun j ↦ (q.2.2 j).1 (mem_univ _)))

theorem large_profile (l : Cap u F 1) (b : Base u (fun _ ↦ k + 1) F)
    (x : Large u F k i X) (t : T ⊆ gains u F (univ \ {i}) X)
    (a : Z ⊆ X i) (e : Z.ncard ≤ 1) :
    L u F (univ \ {i}) T Z (k + 2) ∧ L u F univ T Z 1 := by
  have g : X i ⊆ pool X i := subset_union_left
  have := ncard_le_ncard g
  have := x.size
  exact profile l (b.cap i) ⟨x.part.1,fun j _ ↦ x.base j⟩ (by omega)
    t (a.trans g) e

end FairMany.Cold
