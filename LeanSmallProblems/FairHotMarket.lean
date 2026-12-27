module

public import LeanSmallProblems.FairHotOpt

/-! A closed class of agents with no profitable transfer in a compatible system of offers. -/
@[expose] public section
namespace FairMany.Hot
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}

def ClosedMarket (E : I → I → Prop) (S : Set I) :=
  ∀ i ∈ S, ∀ j, E i j → j ∈ S

variable [Finite I]

/-- Rotate a prescribed edge in a minimal closed class. -/
lemma turn {E : I → I → Prop} (s : ClosedMarket E S) (d : i ∈ S)
    (g : ∀ T ⊆ S, T.Nonempty → ClosedMarket E T → S ⊆ T) (v : E i q) :
    ∃ f : I → I, Function.Injective f ∧ f q = i ∧ ∀ l, l ≠ q → l = f l ∨ E (f l) l := by
  classical
  let u (l : I) (A : Set I) : ℕ := if A = ∅ ∨ ∃ j, A = {j} ∧ E j l then 1 else 0
  let B (l : I) : Set I := {l}
  let F (_ : I) : Set I := ∅
  have good (l j) : u l (F l) ≤ u l (B j) ↔ E j l := by
    by_cases e : E j l <;> simp [u,F,B,e]
  have h : q ∈ Reach u F B i := by
    intro T t o
    by_contra n
    have a : ClosedMarket E (S \ T) := by
      intro l b j y
      exact ⟨s _ b.1 _ y,fun c ↦ b.2 (t j c l ((good _ _).mpr y))⟩
    exact (g _ sdiff_subset ⟨q,s i d q v,n⟩ a d).2 o
  obtain ⟨f,h,e,r⟩ := Growing.move h
  exact ⟨f,h,e,fun l a ↦ (r _ a).imp_right (good _ _).mp⟩

variable {C : I → I → Set G → Prop}

/-- Offers are indexed by source and recipient. Different transfers may
use unallocated goods, provided distinct sources and recipients never conflict. -/
structure Market (C : I → I → Set G → Prop) (W : I → Set G) : Prop where
  loop : ∀ j, C j j (W j)
  apart : ∀ ⦃i j l q A B⦄, i ≠ l → j ≠ q → C i j A → C l q B → Disjoint A B

def Sink (u : I → Set G → R) (W : I → Set G) (C : I → I → Set G → Prop) (S : Set I) :=
  ∀ j ∈ S, ∀ l A, C j l A → u l (W l) ≤ u l A → l ∈ S ∧ u l A ≤ u l (W l)

end FairMany.Hot
