module

public import LeanSmallProblems.FairReserveBill

/-! A single common return component for every recipient and every
residual set. Each of its non-root people costs one item outside
the target package. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F W X Y V P Q : I → Set G} {i j q : I} {D E S T U : Set I}
  {Z A B : Set G} {m n k h d r s t : ℕ}

open Swap

structure Block (W X : I → Set G) (i : I) (D : Set I) : Prop where
  root : i ∈ D
  left : Retain.Closed W X ∅ D
  right : ∀ j ∈ D, ∀ q, (X j ∩ W q).Nonempty → j ≠ i → q ∈ D
  edge : D.ncard ≤ (Items W D \ X i).ncard + 1

variable [Finite I] [Finite G]

theorem block (w : Feasible W) (x : Feasible X) (i : I) :
    ∃ D, Block W X i D := by
  obtain ⟨f,b⟩ := Swap.group w x univ (X i)ᶜ
  let D := {j | f j = f i}
  have d : i ∈ D := rfl
  refine ⟨D,d,?_,?_,?_⟩
  · rintro j s q _ ⟨z,a,t⟩
    by_cases g : z ∈ X i
    · exact x g t ▸ d
    exact (b.together g (mem_univ _) a (mem_univ _) t).symm.trans s
  · rintro j s q ⟨z,a,t⟩ h
    have g : z ∉ X i := fun v ↦ h (x a v)
    exact (b.together g (mem_univ _) t (mem_univ _) a).trans s
  have v := b.cost D (subset_univ _) (fun _ a _ _ g ↦ g.trans a)
  have z := ncard_le_ncard (show f '' D ⊆ {f i} by rintro _ ⟨j,t,rfl⟩; exact t)
  rw [ncard_singleton] at z
  have e := ncard_le_ncard (show edges W X (X i)ᶜ D ⊆ Items W D \ X i from
    fun _ p ↦ ⟨p.2.1,p.1⟩)
  omega

theorem Block.count (c : Block W X i D) (w : Stage u r W) :
    (X i ∩ Items W D).ncard + Nat.card I + r ≤ Nat.card G + 1 := by
  have a := Domain.stock_count w.feasible D
  rw [w.left] at a
  have b := items_bound (O := Dᶜ) w.feasible (fun j _ ↦ w.nonempty j)
  have := ncard_add_ncard_compl D
  have := c.edge
  have z := ncard_inter_add_ncard_sdiff_eq_ncard (Items W D) (X i)
  rw [inter_comm] at z
  omega

omit [Finite I] [Finite G] in
lemma Block.inside (c : Block W X i D)
    (a : ∀ j ∈ D, Y j = W j) (b : ∀ j ∉ D, Y j = X j) (x : Feasible X) :
    X i \ Items W D ⊆ Free Y := by
  rintro z ⟨e,n⟩ j h
  by_cases v : j ∈ D
  · exact n ⟨j,v,a _ v ▸ h⟩
  rw [b _ v] at h
  exact v (x e h ▸ c.root)

omit [Finite I] [Finite G] in
lemma Block.retained (c : Block W X i D) (a : ∀ j ∈ D, Y j = W j)
    (h : ∀ j ∉ D, Y j = X j) (x : Feasible X) :
    Items X (D \ {i}) \ Items W D ⊆ Free W ∩ Free Y := by
  rintro z ⟨⟨j,⟨g,t⟩,p⟩,n⟩
  refine ⟨fun q b ↦ n ⟨q,c.right j g q ⟨z,p,b⟩ t,b⟩,?_⟩
  intro q b
  by_cases v : q ∈ D
  · exact n ⟨q,v,a _ v ▸ b⟩
  rw [h _ v] at b
  exact v (x p b ▸ g)

omit [Finite I] in
theorem Block.release (c : Block W X i D) (w : Stage u r W) (x : Feasible X)
    (v : Meets u W X) :
    ∃ Y, Feasible Y ∧ Meets u W Y ∧ (∀ j ∈ D, Y j = W j) ∧
      (∀ j ∉ D, Y j = X j) ∧
      X i \ Items W D ⊆ Free Y ∧
      (Items W D).ncard + (Free Y).ncard = (Items X D).ncard + (Free X).ncard := by
  obtain ⟨Y,y,a,b⟩ := fixed w.feasible x c.left
  have t : Plan W X W ∅ D Y := ⟨y,fun _ p ↦ False.elim p,a,by simpa using b⟩
  have q := t.shift (disjoint_empty _) x
  simp only [empty_items,ncard_empty,zero_add,union_empty] at q
  exact ⟨Y,y,t.meet v (fun _ _ ↦ le_rfl),a,b,c.inside a b x,q⟩

end FairMany.Retain
