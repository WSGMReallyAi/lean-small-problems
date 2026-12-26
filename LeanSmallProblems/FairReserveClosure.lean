module

public import LeanSmallProblems.FairReservePatch

/-! Outside the fixed packages, keeping an old package forces every
new package it meets to revert as well. The least closed set supplies
an exact obstruction. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F W X Y V P Q : I → Set G} {i j q : I} {D E S T U : Set I}
  {Z A B : Set G} {m n k h d r s t : ℕ}

def Touch (P : I → Set G) (T : Set I) (X : I → Set G) :=
  {j | (X j ∩ Items P T).Nonempty}

def Internal (P : I → Set G) (T : Set I) :=
  ∀ ⦃i j z⦄, i ∈ T → j ∈ T → z ∈ P i → z ∈ P j → i = j

def Closed (W X : I → Set G) (T D : Set I) :=
  ∀ i ∈ D, ∀ j ∉ T, (W i ∩ X j).Nonempty → j ∈ D

def Force (W X : I → Set G) (T S : Set I) : Set I :=
  {i | ∀ D, Disjoint D T → S ⊆ D → Closed W X T D → i ∈ D}

lemma force_in (v : Disjoint D T) (d : S ⊆ D) (c : Closed W X T D) :
    Force W X T S ⊆ D := fun _ h ↦ h D v d c

lemma force_start : S ⊆ Force W X T S := fun _ h _ _ g _ ↦ g h

lemma force_closed : Closed W X T (Force W X T S) :=
  fun i a j b g D d s e ↦ e i (a D d s e) j b g

lemma force_avoid (s : Disjoint S T) : Disjoint (Force W X T S) T := by
  have a : Force W X T S ⊆ Tᶜ :=
    force_in disjoint_compl_left (disjoint_left.mp s) (fun _ _ _ h _ ↦ h)
  exact disjoint_left.mpr fun _ h ↦ a h

lemma closed_iff : Closed W X T D ↔ Disjoint (Items W D) (Items X (D ∪ T)ᶜ) := by
  constructor
  · intro c
    apply disjoint_left.mpr
    rintro z ⟨i,t,g⟩ ⟨j,d,w⟩
    exact d (Or.inl (c i t j (fun v ↦ d (Or.inr v)) ⟨z,g,w⟩))
  rintro e i t j v ⟨z,g,w⟩
  by_contra h
  exact disjoint_left.mp e ⟨i,t,g⟩ ⟨j,fun d ↦ d.elim h v,w⟩

lemma split_iff :
    Split W X P T D ↔ Internal P T ∧ Disjoint D T ∧ Closed W X T D ∧
      Touch P T X \ T ⊆ D ∧ Disjoint D (Touch P T W) := by
  rw [closed_iff]
  constructor
  · rintro ⟨a,b,c,e,f⟩
    refine ⟨b,a,f,?_,disjoint_left.mpr ?_⟩
    · rintro j ⟨⟨z,t,g⟩,n⟩
      by_contra h
      exact disjoint_left.mp e g ⟨j,fun v ↦ v.elim h n,t⟩
    rintro j d ⟨z,w,p⟩
    exact disjoint_left.mp c p ⟨j,d,w⟩
  rintro ⟨a,b,c,e,f⟩
  refine ⟨b,a,disjoint_left.mpr ?_,disjoint_left.mpr ?_,c⟩
  · rintro z w ⟨i,d,p⟩
    exact disjoint_left.mp f d ⟨z,p,w⟩
  rintro z w ⟨i,d,p⟩
  exact d (Or.inl (e ⟨⟨z,p,w⟩,fun v ↦ d (Or.inr v)⟩))

theorem obstruction (w : Feasible W) (x : Feasible X) :
    (∃ D Y, Disjoint D T ∧ Plan W X P T D Y) ↔
      Internal P T ∧ Disjoint (Force W X T (Touch P T X \ T)) (Touch P T W) := by
  constructor
  · rintro ⟨D,Y,a,y⟩
    obtain ⟨b,c,d,e,f⟩ := split_iff.mp (y.split a)
    exact ⟨b,f.mono_left (force_in c e d)⟩
  rintro ⟨a,t⟩
  have b := force_avoid (W := W) (X := X) (S := Touch P T X \ T)
    (T := T) (disjoint_left.mpr fun _ h ↦ h.2)
  obtain ⟨Y,y⟩ := (split_iff.mpr ⟨a,b,force_closed,force_start,t⟩).plan w x
  exact ⟨_,Y,b,y⟩

/-- With no prescribed packages, the whole forward set can be used
for every subsequent choice of recipients outside of which we revert. -/
lemma remove_closed (c : Closed W X ∅ D) (T : Set I) : Closed W X T (D \ T) :=
  fun i a j b g ↦ ⟨c i a.1 j (notMem_empty _) g,b⟩

theorem offer (c : Closed W X ∅ D) (a : Internal P T)
    (f : Items P T ⊆ Items X D) (g : Disjoint (Items P T) (Items W D))
    (x : Feasible X) : Split W X P T (D \ T) := by
  refine split_iff.mpr ⟨a,disjoint_left.mpr (fun _ h ↦ h.2),remove_closed c T,?_,?_⟩
  · rintro j ⟨⟨z,w,p⟩,n⟩
    obtain ⟨i,d,y⟩ := f p
    exact ⟨x y w ▸ d,n⟩
  rw [disjoint_left]
  rintro j h ⟨z,w,p⟩
  exact disjoint_left.mp g p ⟨j,h.1,w⟩

end FairMany.Retain
