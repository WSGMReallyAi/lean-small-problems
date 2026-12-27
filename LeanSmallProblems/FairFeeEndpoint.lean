module

public import LeanSmallProblems.FairFeeDesk

/-! A matching outside a reserved set forces an alternating endpoint outside that same set. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

open Function
variable [Finite I]

lemma endpoint_free (pos : ∀ i, u i ∅ < u i (F i)) (f : Partitioned X)
    (o : j ∉ D) (one : ∀ i ∉ D, i ≠ j → (X i).ncard = 1)
    (a : Feasible Z) (b : Meets u F Z) (s : Single D Z)
    (t : ∀ i ∉ D, Disjoint (Z i) U) :
    ∃ q ∈ Reach u F (offer X D) j, ∃ z ∉ U, EndItem X D j z ∧ u q (F q) ≤ u q {z} := by
  let T := Reach u F (offer X D) j
  have inside : T ⊆ Dᶜ := by
    have g : ClosedFor u F (offer X D) Dᶜ := by
      intro i _ l v h
      rw [show offer X D l = ∅ by simp [Ceiling.offer,h]] at v
      exact (pos i).not_ge v
    exact fun _ e ↦ e _ g o
  by_contra n
  have pick (i : ↥T) : ∃ l : ↥T, l.val ≠ j ∧ X l.val = Z i.val := by
    obtain ⟨z,v⟩ := ncard_eq_one.mp (s _ (inside i.property))
    have r : u i.val (F i.val) ≤ u i.val {z} := by rw [← v]; exact b i.val
    have u' : z ∉ U := disjoint_left.mp (t _ (inside i.property)) (by rw [v]; exact rfl)
    have d : ¬ EndItem X D j z := fun t ↦ n ⟨i,i.property,z,u',t,r⟩
    obtain ⟨l,w⟩ := f.2 z
    have g : l ∉ D := fun t ↦ d (.inr ⟨l,t,w⟩)
    have t : l ≠ j := fun e ↦ d (.inl (e ▸ w))
    obtain ⟨y,c⟩ := ncard_eq_one.mp (one _ g t)
    have eq : X l = {z} := by simp [c,show z = y by simpa [c] using w]
    have lmem : l ∈ T := closed_reach _ _ _ _ _ i.property l (by rw [offer_eq X g,eq]; exact r)
    exact ⟨⟨l,lmem⟩,t,eq.trans v.symm⟩
  choose g hg using pick
  have inj : Injective g := by
    intro i l e
    have c : Z i.val = Z l.val := by rw [← (hg i).2,e,(hg l).2]
    obtain ⟨x,r⟩ := ncard_eq_one.mp (s _ (inside i.property))
    exact Subtype.ext (a (show x ∈ Z i.val by simp [r]) (show x ∈ Z l.val by simp [← c,r]))
  obtain ⟨l,e⟩ := Finite.surjective_of_injective inj ⟨j,root_mem _ _ _ _⟩
  exact (hg l).1 (congrArg Subtype.val e)

end FairMany.Fee
