module

public import LeanSmallProblems.FairLeafBoard

/-! Total use outside the omitted coordinate and the size of the resulting gate. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T U : Set I}
  {A B : Set G} {k r b s h d : ℕ} {a : G}

variable {p : I → ℕ}
open Ceiling

variable [Fintype I] [Finite G]

lemma omit_count (w : Feasible W) (s : ∀ j, j ≠ q → (W j).ncard ≤ p j + 1) :
    Nat.card G + (p q + 1) ≤ Nat.card I + (∑ j, p j) + (Free W).ncard + (W q).ncard := by
  classical
  have h : ∑ j, ((W j).ncard + (if j = q then p q + 1 else 0)) ≤
      ∑ j, (p j + 1 + (if j = q then (W q).ncard else 0)) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases e : j = q
    · subst j; simp only [ite_true]; omega
    simpa [e] using s j e
  simp [Finset.sum_add_distrib] at h
  have := Domain.total w
  have : Nat.card I = Fintype.card I := Nat.card_eq_fintype_card
  omega

lemma Board.cut (w : Board u F p {q} W) (x : Feasible X)
    (g : ∀ j, (W j).Nonempty) (t : q ∈ Path W X i ∅) (c : ∑ j, p j ≤ k) (h : i ≠ q) :
    (Gate W X i {q}).ncard ≤ k := by
  have z := omit_count (p := p) (q := q) w.good w.size
  have o : q ∈ (Path W X i {q})ᶜ := fun a ↦ disjoint_left.mp (path_cut h) a rfl
  have := Plateau.excess_at w.good g o
  have := loss_pos x h t
  have := gate_count w.good x g (T := {q}) (i := i) h
  omega

lemma omit_fill (hu : ∀ j, StrictMono (u j)) (w : Feasible W)
    (s : ∀ j, j ≠ q → (W j).ncard ≤ p j + 1)
    (z : ∀ j, j ≠ q → u j (F j) ≤ u j (W j)) (b : Enough u F q (k + 1))
    (m : Nat.card I + k + ∑ j, p j ≤ Nat.card G + p q) :
    ∃ Y, Board u F p {q} Y ∧ ∀ j, j ≠ q → Y j = W j := by
  obtain ⟨Y,y,r,v⟩ := add_stock w (Subset.refl (Free W)) q
  have a (j) (e : j ≠ q) : u j (F j) ≤ u j (Y j) := by rw [v j e]; exact z j e
  refine ⟨Y,⟨y,fun j ↦ ?_,fun j e ↦ by rw [v j e]; exact s j e⟩,v⟩
  by_cases e : j = q
  · subst j
    apply b.le hu ⟨Y,y,Subset.rfl,a⟩
    have d : Disjoint (W q) (Free W) := disjoint_left.mpr fun _ t f ↦ f q t
    rw [r,ncard_union_eq d]
    have := omit_count w s
    omega
  exact a j e

end FairMany.Retain
