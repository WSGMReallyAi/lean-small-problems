module

public import LeanSmallProblems.FairFeeOffer

/-! Strict improvement within a closed class forces a change of at least one intact offer. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

variable {C : I → I → Set G → Prop} [Finite I]

theorem Closed.broken (c : Closed u W C T S) (w : Feasible W)
    (t : ∀ j ∈ S, (W j).Nonempty) (o : ∀ j ∈ S, ∀ l, Y l = W j → l ∈ T ∧ C j l (W j))
    (m : Meets u W Y) (s : i ∈ S) (d : u i (W i) < u i (Y i)) :
    ∃ j ∈ S, ∀ l, Y l ≠ W j := by
  classical
  have : Nonempty I := ⟨i⟩
  by_contra! a
  choose! f h using a
  have e (j) (z : j ∈ S) : f j ∈ S ∧ u (f j) (Y (f j)) ≤ u (f j) (W (f j)) := by
    have l := m (f j)
    rw [h j z] at l ⊢
    have b := o j z (f j) (h j z)
    exact c _ z _ b.1 _ b.2 l
  have p : Set.InjOn f S := by
    intro j u l v g
    obtain ⟨a,y⟩ := t _ u
    apply w y (show a ∈ W l from ?_)
    rwa [← h l v,← g,h j u]
  have r : f '' S = S := eq_of_subset_of_ncard_le
    (image_subset_iff.mpr (fun j z ↦ (e j z).1)) p.ncard_image.ge
  obtain ⟨j,z,rfl⟩ := (show i ∈ f '' S from r.symm ▸ s)
  exact d.not_ge (e j z).2

end FairMany.Fee
