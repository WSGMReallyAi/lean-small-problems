module

public import LeanSmallProblems.FairLatchThin

/-! Keep the identity of the permitted singleton at the end of the path. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T D : Set I} {A B : Set G}
  {k b d r t : ℕ} {a : G} {K : I → ℕ}

variable {U V : Set G} {Q : I → Set G}


lemma Seat.safe (z : Seat u H S U Z) (w : Feasible W) (g : Meets u H W)
    (s : InStock S U W) (m : ∀ j ∈ S, u j (Z j) ≤ u j (W j))
    (e : a ∈ U) (f : a ∈ Free W) (h : i ∈ S) : u i {a} ≤ u i (Z i) := by
  apply le_of_not_gt
  intro n
  obtain ⟨Y,y,l,o,_⟩ := put (i := i) w ((singleton_subset_iff.mpr f).trans subset_union_right)
  have v (j) (p : j ∈ S) : u j (Z j) ≤ u j (Y j) := by
    by_cases b : j = i
    · rw [b,l]; exact n.le
    rw [o j b]; exact m _ p
  have t : Meets u H Y := by
    intro j
    by_cases b : j = i
    · subst j; exact (z.paid _).trans (v _ h)
    rw [o j b]; exact g j
  have b : InStock S U Y := by
    intro j p
    by_cases b : j = i
    · rw [b,l]
      exact ⟨ncard_singleton _,singleton_subset_iff.mpr e⟩
    rw [o j b]; exact s j p
  exact n.not_ge (by rw [← l]; exact z.best Y y t b v _ h)

variable [Finite I]

theorem Seat.path (z : Seat u H S U Z) (p : ∀ i, u i ∅ < u i (F i))
    (v : ∀ j ∈ S, u j (F j) ≤ u j (Z j))
    (f : Partitioned X) (o : i ∈ S) (one : ∀ j ∈ S, j ≠ i → (X j).ncard = 1) :
    ∃ q ∈ Reach u F (offer X Sᶜ) i, ∃ a ∈ U, EndItem X Sᶜ i a ∧ u q (F q) ≤ u q {a} := by
  let T := Reach u F (offer X Sᶜ) i
  have inside : T ⊆ S := by
    have g : ClosedFor u F (offer X Sᶜ) S := by
      intro j _ l v
      by_contra h
      rw [show offer X Sᶜ l = ∅ by simp [offer,h]] at v
      exact (p j).not_ge v
    exact fun _ e ↦ e _ g o
  by_contra n
  have pick (j : T) : ∃ l : T, l.val ≠ i ∧ X l.val = Z j.val := by
    have a := inside j.property
    obtain ⟨b,r⟩ := ncard_eq_one.mp (z.single _ a).1
    have m : u j.val (F j.val) ≤ u j.val {b} := by rw [← r]; exact v _ a
    have t : b ∈ U := (z.single _ a).2 (by rw [r]; exact rfl)
    have d : ¬ EndItem X Sᶜ i b := fun y ↦ n ⟨j,j.property,b,t,y,m⟩
    obtain ⟨l,w⟩ := f.2 b
    have g : l ∈ S := by by_contra c; exact d (.inr ⟨l,c,w⟩)
    have e : l ≠ i := fun k ↦ d (.inl (k ▸ w))
    obtain ⟨c,h⟩ := ncard_eq_one.mp (one l g e)
    have eq : X l = {b} := by simp [h,show b = c by simpa [h] using w]
    have lmem : l ∈ T := closed_reach _ _ _ _ _ j.property l (by
      rw [offer_eq X (notMem_compl_iff.mpr g),eq]; exact m)
    exact ⟨⟨l,lmem⟩,e,eq.trans r.symm⟩
  choose d hd using pick
  have inj : Function.Injective d := by
    intro a b h
    have c : Z a.val = Z b.val := by rw [← (hd a).2,h,(hd b).2]
    obtain ⟨x,r⟩ := ncard_eq_one.mp (z.single _ (inside a.property)).1
    exact Subtype.ext (z.feasible (show x ∈ Z a.val by simp [r])
      (show x ∈ Z b.val by simp [← c,r]))
  obtain ⟨l,e⟩ := Finite.surjective_of_injective inj ⟨i,root_mem _ _ _ _⟩
  exact (hd l).1 (congrArg Subtype.val e)

end FairMany.Ceiling
