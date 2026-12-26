module

public import LeanSmallProblems.FairBalanceReach

/-! Equality rigidity in the directed count. Every nonempty set of
forced nonroots has an incoming edge. At equality there is precisely
one incoming item per nonroot, and no other old items are lost. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F W X Y V P Q : I → Set G} {i j q : I} {D E S T U : Set I}
  {Z A B : Set G} {m n k h d r s t : ℕ}

open Swap

lemma entering (a : Disjoint S T) (h : U ⊆ Force W X T S \ S) (u' : U.Nonempty) :
    ∃ j ∈ U, ∃ l ∈ Force W X T S \ U, (W l ∩ X j).Nonempty := by
  let D := Force W X T S
  have d : Disjoint D T := force_avoid a
  by_contra g
  have t : D ⊆ D \ U := by
    apply force_in (d.mono_left sdiff_subset)
      (fun _ r ↦ ⟨force_start r,fun p ↦ (h p).2 r⟩)
    intro i e q v z
    exact ⟨force_closed _ e.1 _ v z,fun b ↦ g ⟨q,b,i,e,z⟩⟩
  obtain ⟨j,e⟩ := u'
  exact (t (h e).1).2 e

def Tree (W X : I → Set G) (S D : Set I) : Prop :=
  (∀ j ∈ D \ S, (Link W X D j).ncard = 1) ∧
    Items (Link W X D) (D \ S) = Items W D \ Items X S

variable [Finite I] [Finite G]

lemma link_unit (x : Feasible X) (e : ∀ j ∈ U, (X j).Nonempty)
    (c : (Items X U).ncard ≤ U.ncard) :
    ∀ j ∈ U, (X j).ncard = 1 := by
  intro j d
  have a := items_cut x (singleton_subset_iff.mpr d)
  rw [single_items] at a
  have b := ncard_sdiff_add_ncard_of_subset (singleton_subset_iff.mpr d)
  rw [ncard_singleton] at b
  have := items_bound (O := U \ {j}) x (fun i t ↦ e i t.1)
  have := (ncard_pos (by toFinite_tac)).mpr (e j d)
  omega

theorem tree_iff (x : Feasible X) (a : Disjoint S T) :
    Loss W X S (Force W X T S) = 0 ↔ Tree W X S (Force W X T S) := by
  let D := Force W X T S
  have e : ∀ j ∈ D \ S, (Link W X D j).Nonempty := links a
  have c := items_bound (link_ok x) e
  have y := ncard_sdiff_add_ncard_of_subset (show S ⊆ D from force_start)
  have p := link_items (W := W) (D := D) (S := S) x
  have := ncard_le_ncard p
  change (Items W D \ Items X S).ncard + S.ncard - D.ncard = 0 ↔ Tree W X S D
  constructor
  · exact fun z ↦ ⟨link_unit (link_ok x) e (by omega),eq_of_subset_of_ncard_le p (by omega)⟩
  rintro ⟨q,m⟩
  have b := items_exact (link_ok x) _ 1 q
  rw [m,mul_one] at b
  omega

omit [Finite I] [Finite G] in
theorem tree_unique (w : Feasible W) (g : Tree W X S D) (a : i ∈ D \ S)
    (j' : j ∈ D) (q' : q ∈ D) (b : (W j ∩ X i).Nonempty) (t : (W q ∩ X i).Nonempty) :
    j = q := by
  obtain ⟨z,p,f⟩ := b
  obtain ⟨r,v,o⟩ := t
  obtain ⟨b,h⟩ := ncard_eq_one.mp (g.1 i a)
  have l : z ∈ Link W X D i := ⟨f,j,j',p⟩
  have k : r ∈ Link W X D i := ⟨o,q,q',v⟩
  rw [h,mem_singleton_iff] at l k
  exact w p (by rwa [l,← k])

omit [Finite I] [Finite G] in
theorem no_cycle (w : Feasible W) (a : Disjoint S T) (g : Tree W X S (Force W X T S))
    (h : U ⊆ Force W X T S \ S) (b : ∀ i ∈ U, ∃ j ∈ U, (W j ∩ X i).Nonempty) :
    U = ∅ := by
  by_contra! p
  obtain ⟨i,d,j,s,f⟩ := entering a h p
  obtain ⟨q,e,t⟩ := b i d
  exact s.2 ((tree_unique w g (h d) (h e).1 s.1 t f) ▸ e)

end FairMany.Retain
