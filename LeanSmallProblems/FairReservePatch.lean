module

public import LeanSmallProblems.FairReserveStage

/-! Exactly which three-way choices are feasible? A parcel prescribed on
T has priority. Elsewhere choose the reference or the improvement.
No cross-agent separability is required of the numerical preferences. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F W X Y V P Q : I → Set G} {i j q : I} {D E S T U : Set I}
  {Z A B : Set G} {m n k h d r s t : ℕ}

open Swap

/-- Outside the prescribed set T, use W on D and X elsewhere. -/
def Split (W X P : I → Set G) (T D : Set I) : Prop :=
  Disjoint D T ∧
  (∀ ⦃i j z⦄, i ∈ T → j ∈ T → z ∈ P i → z ∈ P j → i = j) ∧
  Disjoint (Items P T) (Items W D) ∧
  Disjoint (Items P T) (Items X (D ∪ T)ᶜ) ∧
  Disjoint (Items W D) (Items X (D ∪ T)ᶜ)

def Plan (W X P : I → Set G) (T D : Set I) (Y : I → Set G) :=
  Feasible Y ∧ (∀ j ∈ T, Y j = P j) ∧ (∀ j ∈ D, Y j = W j) ∧
    (∀ j ∈ (D ∪ T)ᶜ, Y j = X j)

lemma Plan.split (y : Plan W X P T D Y) (t : Disjoint D T) : Split W X P T D := by
  have a : Items P T = Items Y T :=
    Set.ext fun z ↦ exists_congr fun j ↦ and_congr_right fun h ↦ by rw [y.2.1 _ h]
  have b : Items W D = Items Y D :=
    Set.ext fun z ↦ exists_congr fun j ↦ and_congr_right fun h ↦ by rw [y.2.2.1 _ h]
  have c : Items X (D ∪ T)ᶜ = Items Y (D ∪ T)ᶜ :=
    Set.ext fun z ↦ exists_congr fun j ↦ and_congr_right fun h ↦ by rw [y.2.2.2 _ h]
  unfold Split
  rw [a,b,c]
  refine ⟨t,?_,items_dis y.1 t.symm,items_dis y.1 ?_,items_dis y.1 ?_⟩
  · intro i j z f g p q
    rw [← y.2.1 _ f] at p
    rw [← y.2.1 _ g] at q
    exact y.1 p q
  · exact disjoint_left.mpr fun _ h n ↦ n (Or.inr h)
  exact disjoint_left.mpr fun _ h n ↦ n (Or.inl h)

lemma Split.plan (d : Split W X P T D) (w : Feasible W) (x : Feasible X) :
    ∃ Y, Plan W X P T D Y := by
  classical
  let Y (j) := if j ∈ T then P j else if j ∈ D then W j else X j
  have l (i) (t : i ∈ T) : Y i = P i := by simp [Y,t]
  have m (i) (t : i ∈ D) : Y i = W i := by simp [Y,t,disjoint_left.mp d.1 t]
  have n (i) (t : i ∈ (D ∪ T)ᶜ) : Y i = X i := by
    simp [Y,show i ∉ D from fun h ↦ t (Or.inl h),show i ∉ T from fun h ↦ t (Or.inr h)]
  have loc {i : I} {z : G} (h : z ∈ Y i) :
      (i ∈ T ∧ z ∈ P i) ∨ (i ∈ D ∧ z ∈ W i) ∨ (i ∈ (D ∪ T)ᶜ ∧ z ∈ X i) := by
    by_cases a : i ∈ T
    · exact Or.inl ⟨a,l i a ▸ h⟩
    by_cases b : i ∈ D
    · exact Or.inr (.inl ⟨b,m i b ▸ h⟩)
    have g : i ∈ (D ∪ T)ᶜ := fun h ↦ h.elim b a
    exact Or.inr (.inr ⟨g,n i g ▸ h⟩)
  obtain ⟨_,o,a,b,c⟩ := d
  refine ⟨Y,?_,l,m,n⟩
  intro i j z p q
  rcases loc p with ⟨r,g⟩|⟨r,g⟩|⟨r,g⟩ <;> rcases loc q with ⟨s,h⟩|⟨s,h⟩|⟨s,h⟩
  · exact o r s g h
  · exact False.elim (disjoint_left.mp a ⟨i,r,g⟩ ⟨j,s,h⟩)
  · exact False.elim (disjoint_left.mp b ⟨i,r,g⟩ ⟨j,s,h⟩)
  · exact False.elim (disjoint_left.mp a ⟨j,s,h⟩ ⟨i,r,g⟩)
  · exact w g h
  · exact False.elim (disjoint_left.mp c ⟨i,r,g⟩ ⟨j,s,h⟩)
  · exact False.elim (disjoint_left.mp b ⟨j,s,h⟩ ⟨i,r,g⟩)
  · exact False.elim (disjoint_left.mp c ⟨j,s,h⟩ ⟨i,r,g⟩)
  exact x g h

lemma Plan.meet (y : Plan W X P T D Y) (v : Meets u W X)
    (a : ∀ j ∈ T, u j (W j) ≤ u j (P j)) : Meets u W Y := by
  intro j
  by_cases t : j ∈ T
  · rw [y.2.1 _ t]; exact a j t
  by_cases d : j ∈ D
  · rw [y.2.2.1 _ d]
  rw [y.2.2.2 _ (fun h ↦ h.elim d t)]
  exact v _

lemma Plan.items (y : Plan W X P T D Y) :
    (⋃ i, Y i) = Items P T ∪ Items W D ∪ Items X (D ∪ T)ᶜ := by
  ext z
  constructor
  · intro a
    obtain ⟨j,h⟩ := mem_iUnion.mp a
    by_cases t : j ∈ T
    · exact Or.inl (.inl ⟨j,t,y.2.1 _ t ▸ h⟩)
    by_cases d : j ∈ D
    · exact Or.inl (.inr ⟨j,d,y.2.2.1 _ d ▸ h⟩)
    have g : j ∈ (D ∪ T)ᶜ := fun b ↦ b.elim d t
    exact Or.inr ⟨j,g,y.2.2.2 _ g ▸ h⟩
  rintro ((⟨j,t,g⟩|⟨j,t,g⟩)|⟨j,t,g⟩)
  · exact mem_iUnion.mpr ⟨j,by rwa [y.2.1 j t]⟩
  · exact mem_iUnion.mpr ⟨j,by rwa [y.2.2.1 j t]⟩
  exact mem_iUnion.mpr ⟨j,by rwa [y.2.2.2 j t]⟩

variable [Finite G]

lemma Plan.balance (y : Plan W X P T D Y) (t : Disjoint D T) :
    (Items P T).ncard + (Items W D).ncard + (Items X (D ∪ T)ᶜ).ncard +
      (Free Y).ncard = Nat.card G := by
  obtain ⟨_,_,a,b,c⟩ := y.split t
  rw [← ncard_union_eq a,← ncard_union_eq (disjoint_union_left.mpr ⟨b,c⟩),← y.items,
    show Free Y = (⋃ i, Y i)ᶜ by ext; simp [Free]]
  exact ncard_add_ncard_compl _

end FairMany.Retain
