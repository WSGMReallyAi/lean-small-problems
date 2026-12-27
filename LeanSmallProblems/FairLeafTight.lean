module

public import LeanSmallProblems.FairLeafOmit
public import LeanSmallProblems.FairLeafAll

/-! A maximum fills the ceiling of each priority participant. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T U : Set I}
  {A B : Set G} {k r b s h d : ℕ} {a : G}

variable {p : I → ℕ}
open Ceiling

variable [Fintype I] [Finite G]

lemma Best.tight (v : Best u F p S ∅ W) (hu : ∀ j, StrictMono (u j))
    (m : Nat.card I + ∑ j, p j ≤ Nat.card G) (s : i ∈ S) : p i < (W i).ncard := by
  by_contra! d
  have z := omit_count (q := i) (p := p) v.good (fun j _ ↦ v.size j (notMem_empty _))
  obtain ⟨a,y⟩ := (ncard_pos (s := Free W) (by toFinite_tac)).mp (by omega)
  obtain ⟨Y,f,t,l⟩ := add_stock v.good (singleton_subset_iff.mpr y) i
  have h : u i (W i) < u i (Y i) := by
    rw [t]
    exact hu i ⟨subset_union_left,fun c ↦ y i (c (Or.inr rfl))⟩
  have g (j) : u j (W j) ≤ u j (Y j) := by
    by_cases e : j = i
    · subst j; exact h.le
    rw [l j e]
  have b : Board u F p ∅ Y := by
    refine ⟨f,fun j ↦ (v.base j).trans (g j),fun j _ ↦ ?_⟩
    by_cases e : j = i
    · subst j
      rw [t]
      have := ncard_union_le (W i) {a}
      rw [ncard_singleton] at this
      omega
    rw [l j e]; exact v.size j (notMem_empty _)
  exact h.not_ge (v.top Y b (fun j _ ↦ g j) i ⟨s,notMem_empty _⟩)

end FairMany.Retain
