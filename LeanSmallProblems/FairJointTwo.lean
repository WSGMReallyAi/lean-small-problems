module

public import LeanSmallProblems.FairJointFamily

/-! Two requests with different positive deletion budgets. Four ways
to pay, using remainders, original bundles, or one of each. -/
@[expose] public section
namespace FairMany.Atlas.Joint
open Set
variable {G : Type*} [Finite G] {A B C D : Set G} {a b d e q : ℕ}

def offer (A B : Set G) (d : ℕ) (W : Set G) :=
  (W ⊆ A ∧ W.ncard = d) ∨ B ⊂ W

def jointly (A B C D : Set G) (d e q : ℕ) :=
  ∃ W Z, offer A B d W ∧ offer C D e Z ∧ Disjoint W Z ∧ W.ncard + Z.ncard ≤ q + 2

omit [Finite G] in
lemma jointly.flip (h : jointly A B C D d e q) : jointly C D A B e d q := by
  obtain ⟨W,Z,s,t,p,c⟩ := h
  exact ⟨Z,W,t,s,p.symm,by omega⟩

lemma add_one (sep : Disjoint B D) (cap : B.ncard + D.ncard < Nat.card G) :
    ∃ W, B ⊂ W ∧ Disjoint W D ∧ W.ncard = B.ncard + 1 := by
  obtain ⟨g,_,t⟩ := not_subset.mp (show ¬ (univ : Set G) ⊆ B ∪ D from fun s ↦ by
    have := ncard_le_ncard s
    rw [ncard_univ,ncard_union_eq sep] at this
    omega)
  have h : g ∉ B := fun u ↦ t (.inl u)
  exact ⟨insert g B,ssubset_insert h,disjoint_left.mpr (by
    intro x a b
    rcases a with rfl|v
    · exact t (.inr b)
    exact disjoint_left.mp sep v b),ncard_insert_of_notMem h⟩

lemma mixed (room : q + 2 ≤ Nat.card G) (sz : C.ncard = b + e)
    (h : (B ∩ C).ncard ≤ b) (c : B.ncard + e ≤ q + 1) : jointly A B C D d e q := by
  have l : e ≤ (C \ B).ncard := by
    have := ncard_inter_add_ncard_sdiff_eq_ncard C B
    rw [inter_comm] at this
    omega
  obtain ⟨Z,z,f⟩ := exists_subset_card_eq l
  obtain ⟨W,s,p,m⟩ := add_one (disjoint_sdiff_right.mono_right z) (by omega)
  exact ⟨W,Z,.inr s,.inl ⟨z.trans sdiff_subset,f⟩,p,by omega⟩

lemma remnants (sa : A.ncard = a + d) (sc : C.ncard = b + e)
    (h : (A ∩ C).ncard ≤ a + b) (c : d + e ≤ q + 2) : jointly A B C D d e q := by
  classical
  obtain ⟨P,p,l⟩ := exists_subset_card_eq (s := A ∩ C)
    (min_le_right a (A ∩ C).ncard)
  have la : d ≤ (A \ P).ncard := by rw [ncard_sdiff (p.trans inter_subset_left)]; omega
  obtain ⟨W,w,r⟩ := exists_subset_card_eq la
  have lc : e ≤ (C \ W).ncard := by
    have z := ncard_le_ncard (show C ∩ W ⊆ (A ∩ C) \ P from by grind)
    rw [ncard_sdiff p] at z
    have := ncard_inter_add_ncard_sdiff_eq_ncard C W
    omega
  obtain ⟨Z,z,f⟩ := exists_subset_card_eq lc
  exact ⟨W,Z,.inl ⟨w.trans sdiff_subset,r⟩,.inl ⟨z.trans sdiff_subset,f⟩,
    disjoint_sdiff_right.mono_right z,by omega⟩

lemma ordered (room : q + 2 ≤ Nat.card G) (cap : q ≤ 2 * a + 2 * b + 1)
    (sa : A.ncard = a + d) (sc : C.ncard = b + e)
    (left : A.ncard + B.ncard ≤ q + 2) (right : C.ncard + D.ncard ≤ q + 2)
    (ab : Disjoint A B) (cd : Disjoint C D) (ha : 0 < a) (hb : 0 < b) (o : e ≤ d) :
    jointly A B C D d e q := by
  by_cases t : (B ∩ C).ncard ≤ b
  · exact mixed room sc t (by omega)
  have u := ncard_le_ncard (inter_subset_left (s := B) (t := C))
  have v := ncard_le_ncard (show B ∩ C ⊆ C \ A from fun _ h ↦
    ⟨h.2,fun y ↦ disjoint_left.mp ab y h.1⟩)
  have z := ncard_inter_add_ncard_sdiff_eq_ncard C A
  rw [inter_comm] at z
  by_cases p : e ≤ a + b + 1
  · exact remnants sa sc (by omega) (by omega)
  have eq : B ∩ C = B := eq_of_subset_of_ncard_le inter_subset_left (by omega)
  have sep : Disjoint B D := cd.mono_left
    (show B ⊆ C from fun _ h ↦ (show _ ∈ B ∩ C by rwa [eq]).2)
  obtain ⟨W,s,y,r⟩ := add_one sep (by omega)
  obtain ⟨Z,t,f,g⟩ := add_one y.symm (by omega)
  exact ⟨W,Z,.inr s,.inr t,f.symm,by omega⟩

theorem two_sets (room : q + 2 ≤ Nat.card G) (cap : q ≤ 2 * a + 2 * b + 1)
    (sa : A.ncard = a + d) (sc : C.ncard = b + e)
    (left : A.ncard + B.ncard ≤ q + 2) (right : C.ncard + D.ncard ≤ q + 2)
    (ab : Disjoint A B) (cd : Disjoint C D) (ha : 0 < a) (hb : 0 < b) :
    jointly A B C D d e q := by
  rcases le_total e d with o|o
  · exact ordered room cap sa sc left right ab cd ha hb o
  exact (ordered room (by omega : q ≤ 2 * b + 2 * a + 1) sc sa right left cd ab hb ha o).flip

end FairMany.Atlas.Joint
