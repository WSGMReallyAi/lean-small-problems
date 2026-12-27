module

public import LeanSmallProblems.FairLeafTrap

/-! Raise the floors only for the chosen group and keep everyone else's guarantees. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T U : Set I}
  {A B : Set G} {k r b s h d : ℕ} {a : G}

variable {p : I → ℕ}
open Ceiling

variable [Fintype I] [Finite G]

theorem guard_bursts (hu : ∀ j, StrictMono (u j)) (a : attainable u F)
    (e : ∀ j, u j ∅ < u j (F j)) (t : ∀ j ∈ S, 0 < p j)
    (b : ∀ j ∈ S, Enough u F j (k + 1)) (c : ∑ j, p j ≤ k)
    (m : ∀ j ∈ S, Nat.card I + k + ∑ l, p l ≤ Nat.card G + p j) :
    ∃ H, attainable u H ∧ Meets u F H ∧ (∀ j ∉ S, H j = F j) ∧
      ∀ X, Meets u H X → ∀ i, ¬ Burst u F p S X k i := by
  classical
  obtain ⟨W,w,g,v⟩ := avoid_bursts hu a e t b c m
  let H j := if j ∈ S then W j else F j
  refine ⟨H,⟨W,w,fun j ↦ ?_⟩,fun j ↦ ?_,fun j d ↦ by simp [H,d],fun X h ↦ v X ?_⟩
  · by_cases d : j ∈ S
    · simp [H,d]
    simpa [H,d] using g j
  · by_cases d : j ∈ S
    · simpa [H,d] using g j
    simp [H,d]
  intro j d
  simpa [H,d] using h j

theorem group_prior [Nonempty I] (hu : ∀ j, StrictMono (u j)) (s : Dᶜ.Nonempty)
    (a : Group u F k D) (t : ∀ j ∈ Dᶜ, 0 < p j)
    (b : ∀ j ∈ Dᶜ, Enough u F j (k + 1)) (c : ∑ j, p j ≤ k)
    (m : ∀ j ∈ Dᶜ, Nat.card I + k + ∑ l, p l ≤ Nat.card G + p j) :
    ∃ X, Partitioned X ∧ Efficient u X ∧ Meets u F X ∧ ∀ i, Fails u X k (X i) →
      i ∈ Dᶜ ∧ ¬ Burst u F p Dᶜ X k i := by
  obtain ⟨H,h,g,r,v⟩ := guard_bursts hu a.att a.pos t b c m
  have u' : Group u H k D := by
    refine ⟨h,fun j ↦ (a.pos j).trans_le (g j),fun j d B z y ↦ ?_,fun j d l z o x ↦ ?_⟩
    · rw [r _ (notMem_compl_iff.mpr d)]; exact a.cap j d B z (y.lower g)
    exact (a.quiet j d l z o x).trans (g j)
  obtain ⟨X,x⟩ := Front.panel hu h Dᶜ
  exact ⟨X,x.part,x.po,fun j ↦ (g j).trans (x.base j),fun i f ↦
    ⟨fun d ↦ u'.protect hu x s d f,v X x.base i⟩⟩

end FairMany.Retain
