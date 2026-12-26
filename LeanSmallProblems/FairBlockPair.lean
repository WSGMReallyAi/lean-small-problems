module

public import LeanSmallProblems.FairBlockGroup

/-! A two-person consequence that also applies when the chosen
residuals are not singleton sets. -/
@[expose] public section
namespace FairMany.Plateau
open Set Growing Front Scarf

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {L M k b d r t : ℕ} {v w : I → ℕ} {K : I → ℕ}

open Retain
variable {P V : I → Set G} {D E : Set I}

open Swap
variable {e f s : ℕ} {p : I}

lemma two_menu (n : i ≠ j) (d : Disjoint A B) :
    ∃ P : I → Set G, Internal P {i,j} ∧ P i = B ∧ P j = A ∧ Items P {i,j} = A ∪ B := by
  classical
  let P (r : I) := if r = i then B else A
  have v : P i = B := by simp [P]
  have g : P j = A := by simp [P,n.symm]
  refine ⟨P,?_,v,g,?_⟩
  · rintro l r z (rfl|a) (b|e) t f
    · exact (show l = l from rfl).trans b.symm
    · rw [v] at t
      rw [show r = j from e,g] at f
      exact (disjoint_left.mp d f t).elim
    · rw [show l = j from a,g] at t
      rw [b,v] at f
      exact (disjoint_left.mp d t f).elim
    exact (show l = j from a).trans (show r = j from e).symm
  rw [← singleton_union,items_union,single_items,single_items,v,g,union_comm]

variable [Finite I] [Finite G]

theorem Divide.pair (c : Divide W X i j D) (x : Lock u F X q) (w : Lock u F W p)
    (hu : ∀ r, StrictMono (u r)) (v : A ⊆ X i) (z : B ⊆ W j)
    (h : u j (F j) < u j A) (g : u i (F i) < u i B) :
    2 * (Nat.card G + 2) ≤
      2 * (A.ncard + B.ncard + Nat.card I) + (Changes u F W X \ {i,j}).ncard ∧
    2 * Nat.card G + 6 ≤ 2 * (A.ncard + B.ncard) + 3 * Nat.card I := by
  have d := Disjoint.mono v z (c.bags w.part.1)
  obtain ⟨P,l,t,f,e⟩ := two_menu c.ne d
  have b := c.bound x w hu (mem_insert i {j}) (mem_insert_of_mem _ rfl) l
    (by rw [e]; exact union_subset_union v z) (by
      rintro r (a|a)
      · rwa [a,t]
      rwa [show r = j from a,f])
  rw [ncard_pair c.ne,e,ncard_union_eq d] at b
  exact b

theorem Lock.reciprocal (x : Lock u F X q) (w : Lock u F W p)
    (hu : ∀ r, StrictMono (u r)) (t : Live u F)
    (l : Scale.Claim u X k j i A) (r : Scale.Claim u W b i j B)
    (m : Nat.card G ≤ Nat.card I + k + b)
    (h : k < (Gate W X i {j}).ncard) (g : b < (Gate X W j {i}).ncard) :
    Nat.card G = Nat.card I + k + b ∧ A.ncard = 1 ∧ B.ncard = 1 ∧
    2 * (k + b) ≤ (Changes u F W X \ {i,j}).ncard ∧
    2 * (k + b) + 2 ≤ Nat.card I := by
  obtain ⟨o,f,z,c⟩ := divide w.part x.part (Axis.positive t w.base)
    (Axis.positive t x.base) (l.ne hu).symm m h g
  have := l.count
  have := r.count
  have a := c.pair x w hu l.sub r.sub ((x.base _).trans_lt l.want)
    ((w.base _).trans_lt r.want)
  exact ⟨o,by omega,by omega,by omega,by omega⟩

end FairMany.Plateau
