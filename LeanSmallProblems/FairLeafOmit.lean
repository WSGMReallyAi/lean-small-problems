module

public import LeanSmallProblems.FairLeafHold

/-! A Pareto maximum with one exemption forces a plan without exemptions. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T U : Set I}
  {A B : Set G} {k r b s h d : ℕ} {a : G}

variable {p : I → ℕ}
open Ceiling

variable [Fintype I] [Finite G]

theorem Best.restore (w : Best u F p S {q} W) (hu : ∀ j, StrictMono (u j))
    (x : Burst u F p S X k i) (g : ∀ j, (W j).Nonempty)
    (c : ∑ j, p j ≤ k) (m : Nat.card I + k + ∑ j, p j ≤ Nat.card G + p q)
    (b : Enough u F q (k + 1)) (v : ∀ j ∈ S \ {q}, u j (W j) ≤ u j (X j)) :
    ∃ Z, Board u F p ∅ Z := by
  by_cases d₀ : ∃ Z, Board u F p ∅ Z
  · exact d₀
  obtain ⟨Y,l,y,z,h⟩ := w.toBoard.hold hu x g (w.toBoard.reach x d₀) c
  have e (j) (a : j ≠ q) : (Y j).ncard ≤ p j + 1 := by
    rcases h j a with r|⟨d,r⟩
    · rw [r]; exact w.size _ a
    rw [r]; exact x.fit _ d
  have d (j) (a : j ≠ q) : u j (F j) ≤ u j (Y j) := by
    rcases h j a with r|⟨_,r⟩
    · rw [r]; exact w.base j
    rw [r]; exact x.base j
  obtain ⟨s,f⟩ := x.claim _ _ z
  by_cases a : l = q
  · subst l
    refine ⟨Y,y,fun j ↦ ?_,fun j _ ↦ ?_⟩
    · by_cases r : j = q
      · subst j; exact (x.base q).trans z.want.le
      exact d j r
    by_cases r : j = q
    · subst j; exact f
    exact e j r
  obtain ⟨A,r,lq,_,off⟩ := split_stock y a (show Y q ⊆ Y l ∪ Y q from subset_union_right)
  have size (j) (n : j ≠ q) : (A j).ncard ≤ p j + 1 := by
    by_cases u : j = l
    · subst j; rw [lq]; exact f
    rw [off j u n]; exact e j n
  have pay (j) (n : j ≠ q) : u j (F j) ≤ u j (A j) := by
    by_cases u : j = l
    · subst j; rw [lq]; exact (x.base l).trans z.want.le
    rw [off j u n]; exact d j n
  obtain ⟨Z,k,o⟩ := omit_fill hu r size pay b m
  have better : u l (W l) < u l (Z l) := by
    rw [o l a,lq]
    exact (v l ⟨s,a⟩).trans_lt z.want
  exfalso
  refine better.not_ge (w.top Z k ?_ l ⟨s,a⟩)
  intro j hj
  by_cases n : j = l
  · subst j; exact better.le
  rw [o j hj.2,off j n hj.2]
  rcases h j hj.2 with r|⟨_,r⟩
  · rw [r]
  rw [r]; exact v j hj

end FairMany.Retain
