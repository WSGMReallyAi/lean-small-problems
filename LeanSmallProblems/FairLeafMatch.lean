module

public import LeanSmallProblems.FairLeafOutside

/-! At the joint price boundary a minimum-price failure has only one possible size pattern. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T U : Set I}
  {A B : Set G} {k r b s h d : ℕ} {a : G}

variable {p : I → ℕ}
open Ceiling

def Cheapest (p : I → ℕ) := {j | ∀ l, p j ≤ p l}

variable [Fintype I] [Finite G]

lemma Paid.fit (c : Paid u F p) (hu : ∀ j, StrictMono (u j))
    (b : Enough u F i (k + 1)) (x : Feasible X) (m : Meets u F X)
    (f : Fails u X k (X i)) (d : i ∈ Cheapest p)
    (l : Nat.card G ≤ Nat.card I + k + ∑ j, p j) :
    (X i).ncard = k + p i + 1 ∧ ∀ j, j ≠ i → (X j).ncard = p j + 1 := by
  classical
  obtain ⟨q,A,h⟩ := some_claim hu f
  have big : k + p i < (X i).ncard := by
    have := h.count
    have := c.claim hu b x m h
    have := d q
    omega
  let w j := p j + 1 + if j = i then k else 0
  have lo (j) : w j ≤ (X j).ncard := by
    by_cases e : j = i
    · subst j; simp only [w,ite_true]; omega
    have := c X x m j
    simp [w,e]; omega
  have z : ∑ j, w j = Nat.card I + k + ∑ j, p j := by
    simp [w,Finset.sum_add_distrib,Nat.card_eq_fintype_card]
    omega
  have r : ∑ j, w j = ∑ j, (X j).ncard := by
    refine le_antisymm (Finset.sum_le_sum fun j _ ↦ lo j) ?_
    have := Domain.total x
    omega
  have e j := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ lo j)).mp r j (Finset.mem_univ j)
  refine ⟨?_,fun j n ↦ ?_⟩
  · have := e i
    simp only [w,ite_true] at this
    omega
  simpa [w,n] using (e j).symm

theorem Paid.burst (c : Paid u F p) (hu : ∀ j, StrictMono (u j))
    (b : Enough u F i (k + 1)) (x : Feasible X) (m : Meets u F X)
    (f : Fails u X k (X i)) (d : i ∈ Cheapest p)
    (l : Nat.card G ≤ Nat.card I + k + ∑ j, p j) :
    Burst u F p (Cheapest p) X k i := by
  obtain ⟨e,t⟩ := c.fit hu b x m f d l
  refine ⟨x,m,f,d,fun j n ↦ (t j n).le,fun j A h ↦ ?_⟩
  have := h.count
  have := c.claim hu b x m h
  have := d j
  exact ⟨fun l ↦ le_trans (by omega) (d l),by omega⟩

end FairMany.Retain
