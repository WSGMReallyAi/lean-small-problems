module

public import LeanSmallProblems.FairReserveClosure

/-! Any simultaneous strict improvement on the original total-use
frontier must cross the same signed cost inequality. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F W X Y V P Q : I → Set G} {i j q : I} {D E S T U : Set I}
  {Z A B : Set G} {m n k h d r s t : ℕ}

open Swap

lemma empty_items (W : I → Set G) : Items W ∅ = ∅ := by
  ext; simp [Items]

lemma items_union (W : I → Set G) (D T : Set I) :
    Items W (D ∪ T) = Items W D ∪ Items W T := by
  ext a
  constructor
  · rintro ⟨j,d|d,w⟩
    · exact Or.inl ⟨j,d,w⟩
    exact Or.inr ⟨j,d,w⟩
  rintro (⟨j,d,w⟩|⟨j,d,w⟩)
  · exact ⟨j,Or.inl d,w⟩
  exact ⟨j,Or.inr d,w⟩

lemma fixed (w : Feasible W) (x : Feasible X) (c : Closed W X ∅ D) :
    ∃ Y, Feasible Y ∧ (∀ j ∈ D, Y j = W j) ∧ (∀ j ∉ D, Y j = X j) := by
  have f : Split W X W ∅ D := by
    refine ⟨disjoint_empty _,fun _ _ _ v ↦ False.elim v,?_,?_,closed_iff.mp c⟩ <;>
      simp [empty_items]
  obtain ⟨Y,y,_,m,n⟩ := f.plan w x
  exact ⟨Y,y,m,by simpa using n⟩

variable [Finite G]

lemma Plan.shift (y : Plan W X P T D Y) (t : Disjoint D T) (x : Feasible X) :
    (Items P T).ncard + (Items W D).ncard + (Free Y).ncard =
      (Items X (D ∪ T)).ncard + (Free X).ncard := by
  have := Domain.stock_count x (D ∪ T)
  have := y.balance t
  omega

theorem Stage.bill (w : Stage u r W) (x : Feasible X) (v : Meets u W X)
    (d : Split W X P T D) (g : ∀ j ∈ T, u j (W j) ≤ u j (P j))
    (p : (∃ j ∈ T, u j (W j) < u j (P j)) ∨
      (∃ j ∈ (D ∪ T)ᶜ, u j (W j) < u j (X j))) :
    (Items X (D ∪ T)).ncard + (Free X).ncard <
      (Items P T).ncard + (Items W D).ncard + r := by
  obtain ⟨Y,y⟩ := d.plan w.feasible x
  have a := y.meet v g
  have h : (Free Y).ncard < r := by
    rcases p with ⟨j,t,f⟩|⟨j,t,f⟩
    · exact w.strict y.1 a (i := j) (by rwa [y.2.1 _ t])
    exact w.strict y.1 a (i := j) (by rwa [y.2.2.2 _ t])
  rw [← y.shift d.1 x]
  omega

theorem Stage.return_bound [Nonempty I] (w : Stage u r W) (hu : ∀ i, StrictMono (u i))
    (x : Feasible X) (v : Meets u W X) (c : Closed W X ∅ D) :
    (Items X D).ncard + (Free X).ncard ≤ (Items W D).ncard + r := by
  obtain ⟨Y,y,a,b⟩ := fixed w.feasible x c
  have t : Plan W X W ∅ D Y :=
    ⟨y,fun _ e ↦ False.elim e,a,by simpa using b⟩
  have q := t.shift (disjoint_empty _) x
  simp only [empty_items,ncard_empty,zero_add,union_empty] at q
  have := w.cap hu Y y (t.meet v (fun _ _ ↦ le_rfl))
  omega

theorem Stage.grants (w : Stage u r W) (x : Feasible X) (v : Meets u W X)
    (c : Closed W X ∅ D) (a : Internal P T)
    (f : Items P T ⊆ Items X D) (g : Disjoint (Items P T) (Items W D))
    (p : ∀ j ∈ T, u j (W j) < u j (P j)) (n : T.Nonempty) :
    (Items X (D ∪ T)).ncard + (Free X).ncard <
      (Items P T).ncard + (Items W (D \ T)).ncard + r := by
  obtain ⟨i,s⟩ := n
  have t := w.bill x v (offer c a f g x) (fun j h ↦ (p j h).le) (.inl ⟨i,s,p i s⟩)
  rwa [show D \ T ∪ T = D ∪ T by ext; simp] at t

omit [Finite G] in
lemma single_items (P : I → Set G) (j : I) : Items P {j} = P j := by
  ext; simp [Items]

theorem Stage.charge (w : Stage u r W) (x : Feasible X) (v : Meets u W X)
    (c : Closed W X ∅ D) (s : A ⊆ Items X D) (f : Disjoint A (Items W D))
    (p : u q (X q) < u q A) :
    (Items X (D ∪ {q})).ncard + (Free X).ncard <
      A.ncard + (Items W (D \ {q})).ncard + r := by
  let P := fun _ : I ↦ A
  have a : Internal P {q} :=
    fun _ _ _ h g _ _ ↦ (mem_singleton_iff.mp h).trans (mem_singleton_iff.mp g).symm
  have t := w.grants x v c a (by rwa [single_items]) (by rwa [single_items])
    (by rintro j (rfl : j = q); exact (v _).trans_lt p) (singleton_nonempty _)
  rwa [single_items] at t

end FairMany.Retain
