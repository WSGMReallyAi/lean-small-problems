module

public import LeanSmallProblems.FairReserveCommon

/-! Any group of target packages admits one simultaneous return. The
previous allocation can be chosen on any prescribed reserve frontier.
The retained material can be used to make arbitrary disjoint grants. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F W X Y V P Q : I → Set G} {i j q : I} {D E S T U : Set I}
  {Z A B : Set G} {m n k h d r s t : ℕ}

open Swap

structure Return (W X : I → Set G) (T D : Set I) : Prop where
  roots : T ⊆ D
  left : Retain.Closed W X ∅ D
  right : ∀ j ∈ D, ∀ q, (X j ∩ W q).Nonempty → j ∉ T → q ∈ D
  edge : D.ncard ≤ (Items W D \ Items X T).ncard + T.ncard

variable [Finite I] [Finite G]

theorem team (w : Feasible W) (x : Feasible X) (T : Set I) :
    ∃ D, Return W X T D := by
  obtain ⟨f,b⟩ := Swap.group w x univ (Items X T)ᶜ
  let D := {j | f j ∈ f '' T}
  have d : T ⊆ D := fun j h ↦ ⟨j,h,rfl⟩
  have eq {j q} (s : j ∈ D) (e : f q = f j) : q ∈ D :=
    show f q ∈ f '' T by rw [e]; exact s
  refine ⟨D,d,?_,?_,?_⟩
  · rintro j s q _ ⟨z,a,t⟩
    by_cases g : z ∈ Items X T
    · obtain ⟨l,h,p⟩ := g
      exact x p t ▸ d h
    exact eq s (b.together g (mem_univ _) a (mem_univ _) t).symm
  · rintro j s q ⟨z,a,t⟩ h
    have g : z ∉ Items X T := by
      rintro ⟨l,v,p⟩
      exact h (x p a ▸ v)
    exact eq s (b.together g (mem_univ _) t (mem_univ _) a)
  have v := b.cost D (subset_univ _) (fun _ a _ _ g ↦ eq a g)
  have z := (ncard_le_ncard (show f '' D ⊆ f '' T by rintro _ ⟨j,t,rfl⟩; exact t)).trans
    ncard_image_le
  have e := ncard_le_ncard (show edges W X (Items X T)ᶜ D ⊆ Items W D \ Items X T from
    fun _ p ↦ ⟨p.2.1,p.1⟩)
  omega

theorem Return.count (c : Return W X T D) (w : Stage u r W) :
    (Items X T ∩ Items W D).ncard + Nat.card I + r ≤ Nat.card G + T.ncard := by
  have a := Domain.stock_count w.feasible D
  rw [w.left] at a
  have b := items_bound (O := Dᶜ) w.feasible (fun j _ ↦ w.nonempty j)
  have := ncard_add_ncard_compl D
  have := c.edge
  have z := ncard_inter_add_ncard_sdiff_eq_ncard (Items W D) (Items X T)
  rw [inter_comm] at z
  omega

structure Revert (u : I → Set G → R) (W X Y : I → Set G) (D : Set I) : Prop where
  feasible : Feasible Y
  meet : Meets u W Y
  back : ∀ j ∈ D, Y j = W j
  stay : ∀ j ∉ D, Y j = X j

omit [Finite I] [Finite G] in
lemma Revert.free (y : Revert u W X Y D) (d : T ⊆ D) (x : Feasible X) :
    Items X T \ Items W D ⊆ Free Y := by
  rintro z ⟨⟨i,t,e⟩,n⟩ j h
  by_cases v : j ∈ D
  · exact n ⟨j,v,y.back _ v ▸ h⟩
  rw [y.stay _ v] at h
  exact v (x e h ▸ d t)

omit [Finite I] [Finite G] in
lemma Revert.make (w : Stage u r W) (x : Feasible X)
    (v : Meets u W X) (a : Retain.Closed W X ∅ D) :
    ∃ Y, Revert u W X Y D := by
  obtain ⟨Y,y,t,b⟩ := fixed w.feasible x a
  have p : Plan W X W ∅ D Y := ⟨y,fun _ e ↦ False.elim e,t,by simpa using b⟩
  exact ⟨Y,y,p.meet v (fun _ _ ↦ le_rfl),t,b⟩

omit [Finite I] [Finite G] in
lemma Revert.preserve (y : Revert u W X Y D) :
    Free X \ Items W D ⊆ Free Y := by
  rintro z ⟨e,n⟩ j h
  by_cases v : j ∈ D
  · exact n ⟨j,v,y.back _ v ▸ h⟩
  rw [y.stay _ v] at h
  exact e _ h

theorem common (w : Stage u r W) (x : Feasible X) (v : Meets u W X) (T : Set I) :
    ∃ D Y, Return W X T D ∧ Revert u W X Y D ∧
      (Items X T \ Free Y).ncard + Nat.card I + r ≤ Nat.card G + T.ncard := by
  obtain ⟨D,c⟩ := team w.feasible x T
  obtain ⟨Y,y⟩ := Revert.make w x v c.left
  refine ⟨D,Y,c,y,?_⟩
  have p : Items X T \ Free Y ⊆ Items X T ∩ Items W D :=
    fun _ f ↦ ⟨f.1,by_contradiction fun n ↦ f.2 (y.free c.roots x ⟨f.1,n⟩)⟩
  have := ncard_le_ncard p
  have := c.count w
  omega

end FairMany.Retain
