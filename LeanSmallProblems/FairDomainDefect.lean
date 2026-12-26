module

public import LeanSmallProblems.FairDomainHall

/-! The exact obstruction is the smallest possible number of duplicate
uses. A coalition cut prices all overlaps simultaneously, even if a
good is requested by several different agents. -/
@[expose] public section
namespace FairMany.Domain
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y W P Q : I → Set G} {i j q : I} {S T D E J U : Set I}
  {Z A B : Set G} {C K : I → Set G → Prop} {d : I → ℕ} {s t h r b k : ℕ}

open Sum

def Deficit (P : I → Set G) (d : I → ℕ) (h : ℕ) :=
  ∀ T : Finset I, ∑ i ∈ T, d i ≤ (Access.area P T).ncard + h

def extra (P : I → Set G) (h : ℕ) (i : I) : Set (G ⊕ Fin h) :=
  (inl '' P i) ∪ range inr

variable [Finite G]

lemma pad (g : Deficit P d h) : Access.Hall (extra P h) d := by
  intro T
  by_cases r : T.Nonempty
  · obtain ⟨j,e⟩ := r
    have o : Disjoint (inl '' Access.area P T : Set (G ⊕ Fin h)) (range inr) := by
      rw [disjoint_left]
      rintro _ ⟨a,_,rfl⟩ ⟨b,f⟩; cases f
    have s : inl '' Access.area P T ∪ range inr ⊆ Access.area (extra P h) T := by
      rintro _ (⟨a,⟨i,w,t⟩,rfl⟩ | b)
      · exact ⟨i,w,Or.inl ⟨a,t,rfl⟩⟩
      exact ⟨j,e,Or.inr b⟩
    have y := ncard_le_ncard s
    rw [ncard_union_eq o,ncard_image_of_injective _ inl_injective,
      ncard_range_of_injective inr_injective,Nat.card_fin] at y
    exact (g T).trans y
  simp [Finset.not_nonempty_iff_eq_empty.mp r]

variable [Fintype I]

lemma bridge (e : ∀ i, d i ≤ (P i).ncard) (g : Deficit P d h) :
    ∃ X : I → Set G, (∀ i, X i ⊆ P i ∧ (X i).ncard = d i) ∧
      (∑ i, d i) ≤ (⋃ i, X i).ncard + h := by
  obtain ⟨W,w,s,t⟩ := Access.hall_iff.mp (pad g)
  let Y (i) := inl ⁻¹' W i
  have pick (i) : ∃ B, Y i ⊆ B ∧ B ⊆ P i ∧ B.ncard = d i := by
    have f : Y i ⊆ P i := by
      intro a v
      rcases s i v with ⟨b,u',d⟩|⟨b,d⟩
      · exact inl.inj d ▸ u'
      cases d
    have z : inl '' Y i ⊆ W i := image_preimage_subset _ _
    have y := ncard_le_ncard z
    rw [ncard_image_of_injective _ inl_injective,t] at y
    exact exists_subsuperset_card_eq f y (e i)
  choose X a b u' using pick
  have q : (⋃ i, W i) ⊆ inl '' (⋃ i, X i) ∪ range inr := by
    intro r z
    obtain ⟨i,v⟩ := mem_iUnion.mp z
    cases r with
    | inl y => exact Or.inl ⟨y,mem_iUnion.mpr ⟨i,a i v⟩,rfl⟩
    | inr y => exact Or.inr ⟨y,rfl⟩
  have r := (ncard_le_ncard q).trans (ncard_union_le _ _)
  rw [ncard_image_of_injective _ inl_injective,ncard_range_of_injective inr_injective,
    Nat.card_fin,← w.sum_sizes] at r
  exact ⟨X,fun i ↦ ⟨b i,u' i⟩,by simpa only [t] using r⟩

lemma charges (a : ∀ i, X i ⊆ P i) (d' : ∀ i, (X i).ncard = d i)
    (e : (∑ i, d i) ≤ (⋃ i, X i).ncard + h) : Deficit P d h := by
  classical
  intro T
  let Y (i) := if i ∈ T then (∅ : Set G) else X i
  have sub : (⋃ i, X i) ⊆ Access.area P T ∪ ⋃ i, Y i := by
    intro l v
    obtain ⟨j,w⟩ := mem_iUnion.mp v
    by_cases t : j ∈ T
    · exact Or.inl ⟨j,t,a j w⟩
    exact Or.inr (mem_iUnion.mpr ⟨j,by simpa only [Y,ite_eq_right t] using w⟩)
  have m := (ncard_le_ncard sub).trans (ncard_union_le _ _)
  have b := ncard_iUnion_le_of_fintype Y
  have z : (∑ i ∈ T, d i) + (∑ i, (Y i).ncard) = ∑ i, d i := by
    have w : (∑ i ∈ T, d i) = ∑ i, if i ∈ T then d i else 0 := by
      rw [← Finset.sum_filter,show Finset.univ.filter (fun i ↦ i ∈ T) = T by ext; simp]
    rw [w,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases t : i ∈ T <;> simp [Y,t,d']
  omega

def Conflict (C : I → Set G → Prop) (Z : Set G) (s h : ℕ) :=
  ∃ X : I → Set G, (∀ i, X i ⊆ Zᶜ ∧ C i (X i)) ∧
    (∑ i, (X i).ncard) + s ≤ Nat.card G ∧
    (∑ i, (X i).ncard) ≤ (⋃ i, X i).ncard + h

theorem defect_iff :
    Conflict C Z s h ↔ ∃ d P, Menu C Z P d ∧
      (∑ i, d i) + s ≤ Nat.card G ∧ Deficit P d h := by
  constructor
  · rintro ⟨X,g,w,t⟩
    choose P p f using fun i ↦ mode_iff.mp (g i)
    exact ⟨_,P,p,w,charges f (fun _ ↦ rfl) t⟩
  rintro ⟨d,P,p,w,t⟩
  obtain ⟨X,x,c⟩ := bridge (fun i ↦ (p i).1.2.1) t
  refine ⟨X,fun i ↦ ⟨(x i).1.trans (p i).1.1,(p i).1.2.2 _ (x i).1 (x i).2⟩,?_⟩
  have g (i) := (x i).2
  simp only [g]
  exact ⟨w,c⟩

theorem zero : Conflict C Z s 0 ↔ Fits C Z s := by
  rw [defect_iff,fits_iff]
  simp only [Deficit,Access.Hall,Nat.add_zero]

end FairMany.Domain
