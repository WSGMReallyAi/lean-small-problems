module

public import LeanSmallProblems.FairPlateauCredit

/-! The same hybrid is tested against both original rows. The two
groups that lose their strict premium lie on opposite sides of the
cut, and none of the specified recipients is charged. -/
@[expose] public section
namespace FairMany.Plateau
open Set Growing Front Scarf

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {L M k b d r t : ℕ} {v w : I → ℕ} {K : I → ℕ}

open Retain
variable {P V : I → Set G} {D E : Set I}

variable {p : I}

def Changes (u : I → Set G → R) (F X W : I → Set G) :=
  (Strong u F X \ Strong u F W) ∪ (Strong u F W \ Strong u F X)

lemma reverse_plan (y : Plan W X P T D Y) :
    Plan X W P T (D ∪ T)ᶜ Y := by
  refine ⟨y.1,y.2.1,y.2.2.2,?_⟩
  intro j h
  have d : j ∈ D := by
    by_contra z
    exact h (Or.inl (fun e ↦ e.elim z (fun n ↦ h (Or.inr n))))
  exact y.2.2.1 _ d

lemma changes_sub (b : Disjoint D T) :
    Lost u F X W D ∪ Lost u F W X (D ∪ T)ᶜ ⊆ Changes u F X W \ T := by
  rintro _ (⟨m,g⟩|⟨m,g⟩)
  · exact ⟨Or.inl g,disjoint_left.mp b m⟩
  exact ⟨Or.inr g,fun t ↦ m (Or.inr t)⟩

variable [Finite I] [Finite G]

theorem Lock.both (x : Lock u F X q) (w : Lock u F W p) (hu : ∀ j, StrictMono (u j))
    (y : Plan W X P T D Y) (b : Disjoint D T) (z : ∀ i ∈ T, u i (F i) < u i (P i)) :
    2 * (Free Y).ncard ≤ (Changes u F X W \ T).ncard ∧
    ((Free Y).ncard + (Free Y).ncard = (Changes u F X W \ T).ncard →
      u q (Y q) = u q (F q) ∧ u p (Y p) = u p (F p)) := by
  have v := pay_three x w.base y z
  have l := x.reserve hu y.1 v
  have r := w.reserve hu y.1 v
  rw [lost_eq y z] at l
  rw [lost_eq (reverse_plan y) z] at r
  have d : Disjoint (Lost u F X W D) (Lost u F W X (D ∪ T)ᶜ) :=
    disjoint_left.mpr fun _ a t ↦ t.1 (Or.inl a.1)
  have a := ncard_le_ncard (changes_sub (u := u) (X := X) (W := W) (F := F) b)
  rw [ncard_union_eq d] at a
  exact ⟨by omega,fun e ↦ ⟨l.2 (by omega),r.2 (by omega)⟩⟩

theorem Lock.pair (x : Lock u F X q) (w : Lock u F W p) (hu : ∀ j, StrictMono (u j))
    (y : Plan W X P T D Y) (b : Disjoint D T) (z : ∀ i ∈ T, u i (F i) < u i (P i)) :
    2 * (Free Y).ncard + T.ncard ≤ Nat.card I ∧
    (2 * (Free Y).ncard + T.ncard = Nat.card I → q ∉ T ∧ p ∉ T) := by
  have d := x.both w hu y b z
  have a := ncard_le_ncard (show Changes u F X W \ T ⊆ Tᶜ from fun _ a ↦ a.2)
  have r := ncard_add_ncard_compl T
  refine ⟨by omega,fun e ↦ ?_⟩
  obtain ⟨g,t⟩ := d.2 (by omega)
  exact ⟨fun h ↦ (z q h).ne (g.symm.trans (congrArg _ (y.2.1 q h))),
    fun h ↦ (z p h).ne (t.symm.trans (congrArg _ (y.2.1 p h)))⟩

theorem Lock.mix (x : Lock u F X q) (w : Lock u F W p) (hu : ∀ j, StrictMono (u j))
    (e : Live u F) (y : Plan W X P T D Y) (b : Disjoint D T) (c : S ⊆ D ∪ T)
    (z : ∀ i ∈ T, u i (F i) < u i (P i)) :
    2 * ((Items X S).ncard + Nat.card I + T.ncard + Credit W X S T D) ≤
      2 * (Nat.card G + S.ncard + (Items P T).ncard) + (Changes u F X W \ T).ncard := by
  have := y.reserve w.part.1 x.part.1 (Axis.positive e w.base) (Axis.positive e x.base) b c
  have := (x.both w hu y b z).1
  omega

end FairMany.Plateau
