module

public import LeanSmallProblems.FairEnvelopeSplit

/-! Intersecting families of envied witnesses, and a matching
obstruction with identical, three-level preferences. -/
@[expose] public section
namespace FairMany.Envelope
open Set
variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {E F : Set G → Prop} {S : Set (Set G)}

/-- Every strict preference for a disjoint bundle already has an
envied subbundle of an allowed shape. -/
def witnessed (E : Set G → Prop) (u : I → Set G → R) :=
  ∀ i A B, Disjoint A B → u i A < u i B → ∃ W ⊆ B, E W ∧ u i A < u i W

def overlap (S : Set (Set G)) :=
  ∀ A ∈ S, ∀ B ∈ S, ¬ Disjoint A B

def hits (D : Set G) (S : Set (Set G)) := ∀ A ∈ S, ¬ Disjoint A D

def criterion (E F : Set G → Prop) :=
  ∀ S : Set (Set G), S.Nonempty → (∀ A ∈ S, E A) → overlap S → ∃ D, F D ∧ hits D S

theorem via_hits [Nonempty I] (m : ∀ i, Monotone (u i)) (core : cores u)
    (w : witnessed E u) (empty : F ∅) (single : ∀ g, F {g})
    (down : ∀ A B, A ⊆ B → F B → F A) (hit : criterion E F) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ shared (fun _ ↦ F) u Y := by
  classical
  obtain ⟨P,p,e,r,dom⟩ := core_start m core
  have fair : shared (fun _ ↦ F) u P := by
    intro j
    let S : Set (Set G) := {A | A ⊆ P j ∧ E A ∧ ∃ i, u i (P i) < u i A}
    have inter : overlap S := by
      rintro A ⟨a,_,i,f⟩ B ⟨b,_,l,q⟩ dis
      rcases either_side j m r (dom j) a with h|h
      · exact f.not_ge (h i)
      exact q.not_ge ((m l (show B ⊆ P j \ A from fun _ t ↦
        ⟨b t,fun x ↦ disjoint_left.mp dis x t⟩)).trans (h l))
    obtain ⟨D,d,c⟩ : ∃ D, F D ∧ hits D S := by
      by_cases a : S.Nonempty
      · exact hit S a (fun _ h ↦ h.2.1) inter
      exact ⟨∅,empty,fun _ h ↦ False.elim (a ⟨_,h⟩)⟩
    refine ⟨D ∩ P j,inter_subset_right,down _ _ inter_subset_left d,fun i ↦ ?_⟩
    by_contra! envy
    have ne : i ≠ j := by
      rintro rfl
      exact envy.not_ge (m i sdiff_subset)
    obtain ⟨A,b,v,g⟩ := w i (P i) (P j \ (D ∩ P j))
      (disjoint_left.mpr fun _ x y ↦ ne (p x y.1)) envy
    exact c A ⟨b.trans sdiff_subset,v,i,g⟩
      (disjoint_left.mpr fun _ t h ↦ (b t).2 ⟨h,(b t).1⟩)
  obtain ⟨Y,y,b,f,_⟩ := complete m (fun _ ↦ single) p e fair
  exact ⟨Y,y,b,f⟩

def wins (S : Set (Set G)) (A : Set G) := ∃ W ∈ S, W ⊆ A

open scoped Classical in
noncomputable def levels (S : Set (Set G)) (A : Set G) : ℕ :=
  if wins S A then if A = univ then 2 else 1 else 0

omit [Finite G] in
lemma levels_mono (S : Set (Set G)) : Monotone (levels S) := by
  classical
  intro A B p
  by_cases h : wins S A
  · obtain ⟨W,w,s⟩ := h
    have b : wins S B := ⟨W,w,s.trans p⟩
    simp only [levels,ite_eq_left b,ite_eq_left (show wins S A from ⟨W,w,s⟩)]
    split_ifs <;> first | omega | grind
  simp [levels,h]

omit [Finite G] in
lemma separate (inter : overlap S) {A B : Set G} (dis : Disjoint A B)
    (a : wins S A) (b : wins S B) : False := by
  obtain ⟨U,f,p⟩ := a
  obtain ⟨V,g,q⟩ := b
  exact inter U f V g (dis.mono p q)

omit [Finite I] [Finite G] in
lemma levels_witness (inter : overlap S) (sub : ∀ A ∈ S, E A) :
    witnessed E (fun _ : I ↦ levels S) := by
  classical
  intro _ A B dis gain
  have w : wins S B := by
    by_contra z
    simp [levels,z] at gain
  have a : ¬ wins S A := fun h ↦ separate inter dis h w
  obtain ⟨W,s,b⟩ := w
  refine ⟨W,b,sub W s,?_⟩
  simp only [levels,ite_eq_right a,ite_eq_left (show wins S W from ⟨W,s,Subset.rfl⟩)]
  split <;> omega

omit [Finite I] [Finite G] in
lemma identical (v : Set G → R) : cores (fun _ : I ↦ v) :=
  fun _ B ↦ ⟨B,Subset.rfl,rfl,fun _ _ _ ↦ le_rfl⟩

omit [Finite I] [Finite G] in
theorem must_hit [Nontrivial I] (ne : S.Nonempty) (inter : overlap S)
    {X : I → Set G} (x : Feasible X) (p : Efficient (fun _ ↦ levels S) X)
    (f : shared (fun _ ↦ F) (fun _ ↦ levels S) X) :
    ∃ D, F D ∧ hits D S := by
  classical
  obtain ⟨W,w⟩ := ne
  have top : levels S univ = 2 := by simp [levels,show wins S univ from ⟨W,w,subset_univ _⟩]
  obtain ⟨i,alone⟩ : ∃ i, ∀ j, j ≠ i → ¬ wins S (X j) := by
    by_cases h : ∃ i, wins S (X i)
    · obtain ⟨i,b⟩ := h
      exact ⟨i,fun j a z ↦ separate inter (disjoint_left.mpr fun _ r s ↦ a (x r s)) z b⟩
    push Not at h
    exact ⟨Classical.arbitrary I,fun j _ ↦ h j⟩
  let Z (j : I) : Set G := if j = i then univ else ∅
  have z : Feasible Z := by
    intro a b g h t
    simp [Z] at h t
    exact h.trans t.symm
  have up (j) : levels S (X j) ≤ levels S (Z j) := by
    by_cases e : j = i
    · exact levels_mono _ (by simp [Z,e])
    simp [levels,alone j e]
  have large := p Z z up i
  change levels S (Z i) ≤ levels S (X i) at large
  rw [show Z i = univ by simp [Z],top] at large
  have all : X i = univ := by
    unfold levels at large
    split_ifs at large <;> first | assumption | omega
  obtain ⟨j,diff⟩ := exists_ne i
  obtain ⟨D,_,d,b⟩ := f i
  refine ⟨D,d,fun A a dis ↦ ?_⟩
  have win : wins S (X i \ D) := ⟨A,a,fun _ t ↦ ⟨by rw [all]; trivial,disjoint_left.mp dis t⟩⟩
  have bad := b j
  simp only [levels,ite_eq_left win,ite_eq_right (alone j diff)] at bad
  split at bad <;> omega

/-- Exact for every fixed population of at least two people. Necessity
uses only identical utilities with values in {0,1,2}. -/
theorem exact_test (I : Type*) [Finite I] [Nontrivial I] (empty : F ∅)
    (single : ∀ g, F {g}) (down : ∀ A B, A ⊆ B → F B → F A) :
    criterion E F ↔ ∀ u : I → Set G → ℕ, (∀ i, Monotone (u i)) → cores u → witnessed E u →
      ∃ Y, Partitioned Y ∧ Efficient u Y ∧ shared (fun _ ↦ F) u Y := by
  refine ⟨fun h _ m c w ↦ via_hits m c w empty single down h,?_⟩
  intro yes S ne sub inter
  obtain ⟨X,x,p,f⟩ := yes (fun _ ↦ levels S) (fun _ ↦ levels_mono S)
    (identical _) (levels_witness inter sub)
  exact must_hit ne inter x.1 p f

end FairMany.Envelope
