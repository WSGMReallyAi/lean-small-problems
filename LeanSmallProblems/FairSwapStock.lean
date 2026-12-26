module

public import LeanSmallProblems.FairSwapComponents

/-! Counting usable components. A component without a marked item
charges all its members to their original items. A marked component
needs only one label plus its shared items. -/
@[expose] public section
namespace FairMany.Swap
open Set Growing

variable {I G : Type*} {X Y : I → Set G} {O S T : Set I}
  {A B : Set G} {f : I → I} {i : I} {x : G}

def zone (f : I → I) (O S : Set I) := {l ∈ O | f l ∈ S}
def marks (X : I → Set G) (f : I → I) (O : Set I) (B : Set G) :=
  f '' {l ∈ O | (X l ∩ B).Nonempty}

def charged (X Y : I → Set G) (f : I → I) (O S : Set I) :=
  edges X Y univ (zone f O S) ∪ Items X (zone f O Sᶜ)

lemma cost_old (p : x ∈ charged X Y f O S) : x ∈ Items X O := by
  rcases p with ⟨_,⟨i,a,u⟩,_⟩|⟨i,a,u⟩ <;> exact ⟨i,a.1,u⟩

lemma omit_new (p : x ∈ charged X Y f O S) (m : marks X f O B ⊆ S)
    (b : x ∈ B) : x ∈ Items Y O := by
  rcases p with ⟨_,_,⟨i,a,u⟩⟩|⟨i,a,u⟩
  · exact ⟨i,a.1,u⟩
  exact (a.2 (m ⟨i,⟨a.1,x,u,b⟩,rfl⟩)).elim

lemma save (p : Feasible X) (v : x ∈ X i) (r : f i ∈ S) (d : x ∉ Items Y O) :
    x ∉ charged X Y f O S := by
  rintro (⟨_,_,⟨q,h,a⟩⟩|⟨q,h,a⟩)
  · exact d ⟨q,h.1,a⟩
  exact h.2 (by rwa [p a v])

lemma apart (p : Feasible X) (off : i ∉ O) (v : x ∈ Items X O) : x ∉ X i := by
  obtain ⟨q,r,u⟩ := v
  exact fun e ↦ off (p u e ▸ r)

lemma items_dis (p : Feasible X) (z : Disjoint S T) : Disjoint (Items X S) (Items X T) := by
  apply disjoint_left.mpr
  rintro _ ⟨i,g,a⟩ ⟨j,h,b⟩
  exact disjoint_left.mp z g (by rwa [p a b])

variable [Finite I] [Finite G]

omit [Finite I] in
lemma items_bound (p : Feasible X) (live : ∀ i ∈ O, (X i).Nonempty) :
    O.ncard ≤ (Items X O).ncard := by
  have a (l : O) : ∃ x, x ∈ X l := live _ l.property
  choose y h using a
  have inj : Function.Injective y := fun l q e ↦ Subtype.ext
    (p (h l) (by rw [e]; exact h q))
  have b := ncard_le_ncard (show range y ⊆ Items X O by
    rintro _ ⟨i,rfl⟩
    exact ⟨i,i.property,h i⟩)
  rwa [ncard_range_of_injective inj,Nat.card_coe_set_eq] at b

theorem Grouping.bill (h : Grouping X Y O univ f)
    (p : Feasible X) (live : ∀ i ∈ O, (X i).Nonempty) (S : Set I) :
    O.ncard ≤ S.ncard + (charged X Y f O S).ncard := by
  have c := h.cost (zone f O S) (fun _ a ↦ a.1)
    (fun _ a _ o e ↦ ⟨o,e.symm ▸ a.2⟩)
  have b := ncard_le_ncard (show f '' zone f O S ⊆ S by
    rintro _ ⟨i,z,rfl⟩; exact z.2)
  have d : Disjoint (zone f O S) (zone f O Sᶜ) :=
    disjoint_left.mpr fun _ v w ↦ w.2 v.2
  have a := ncard_union_eq d
  rw [show zone f O S ∪ zone f O Sᶜ = O by ext; simp [zone]; tauto] at a
  have z : Disjoint (edges X Y univ (zone f O S)) (Items X (zone f O Sᶜ)) :=
    (items_dis p d).mono_left (fun _ e ↦ e.2.1)
  have g := items_bound (O := zone f O Sᶜ) p (fun _ e ↦ live _ e.1)
  rw [charged,ncard_union_eq z]
  omega

omit [Finite I] in
/-- Each marked component gives a different item that can be freed by
switching. Extra items, including ones originally held by the two
designated people, may be counted separately. -/
lemma marks_bound (p : Feasible X) (s : S ⊆ marks X f O B)
    (take : ∀ l ∈ O, f l ∈ S → ∀ x ∈ X l, x ∈ B → x ∈ A) :
    S.ncard ≤ A.ncard := by
  have a (z : S) : ∃ l ∈ O, f l = z.val ∧ ∃ x ∈ X l, x ∈ B := by
    obtain ⟨l,⟨e,x,u,b⟩,h⟩ := s z.property
    exact ⟨l,e,h,x,u,b⟩
  choose l g h y v w using a
  have inj : Function.Injective y := by
    intro i j e
    have q := p (v i) (show y i ∈ X (l j) by rw [e]; exact v j)
    exact Subtype.ext ((h i).symm.trans ((congrArg f q).trans (h j)))
  have b := ncard_le_ncard (show range y ⊆ A by
    rintro _ ⟨i,rfl⟩
    exact take _ (g i) ((h i).symm ▸ i.property) _ (v i) (w i))
  rwa [ncard_range_of_injective inj,Nat.card_coe_set_eq] at b

end FairMany.Swap
