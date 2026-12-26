module

public import LeanSmallProblems.FairDomainTrade

/-! A set-valued replacement law. Reserve the exact goods needed by
the proposed packages and pay only the remaining people. -/
@[expose] public section
namespace FairMany.Domain
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y W P Q : I → Set G} {i j q : I} {S T D E J U : Set I}
  {Z A B : Set G} {C K : I → Set G → Prop} {d : I → ℕ} {s t h r b k : ℕ}

def pinned (C : I → Set G → Prop) (D : Set I) (P : I → Set G) (i : I) (A : Set G) :=
  C i A ∧ (i ∈ D → A = P i)

def rest (C : I → Set G → Prop) (D : Set I) (i : I) (A : Set G) :=
  (i ∉ D → C i A) ∧ (i ∈ D → A = ∅)

def Allowed (C : I → Set G → Prop) (D : Set I) (P : I → Set G) (Z : Set G) :=
  Disjoint (Items P D) Z ∧ (∀ i ∈ D, C i (P i)) ∧
    ∀ i ∈ D, ∀ j ∈ D, ∀ a ∈ P i, a ∈ P j → i = j

lemma remove (x : Witness (pinned C D P) Z X) :
    Allowed C D P Z ∧ ∃ Y, Witness (rest C D) (Z ∪ Items P D) Y ∧
      Free Y = Free X ∪ Items P D ∧ Disjoint (Free X) (Items P D) ∧ ∀ i ∉ D, Y i = X i := by
  classical
  obtain ⟨f,z,s⟩ := x
  have same (i) (d : i ∈ D) : P i = X i := ((s i).2 d).symm
  have q : Disjoint (Free X) (Items P D) := by
    rw [disjoint_left]
    rintro a w ⟨i,d,v⟩
    exact w i (by rwa [← same _ d])
  let Y i := if i ∈ D then ∅ else X i
  have o (i) (t : i ∉ D) : Y i = X i := by simp [Y,t]
  have p (i) (a) (w : a ∈ Y i) : i ∉ D ∧ a ∈ X i := by
    by_cases t : i ∈ D
    · simp [Y,t] at w
    exact ⟨t,by rwa [o i t] at w⟩
  have e : Free Y = Free X ∪ Items P D := by
    ext a
    constructor
    · intro w
      by_cases b : a ∈ Free X
      · exact Or.inl b
      obtain ⟨i,g⟩ := not_forall_not.mp b
      have d : i ∈ D := by by_contra n; exact w i (by rwa [o _ n])
      exact Or.inr ⟨i,d,by rwa [same i d]⟩
    rintro (b|⟨j,d,v⟩) i w
    · exact b _ (p _ _ w).2
    rw [same j d] at v
    exact (p _ _ w).1 (f v (p _ _ w).2 ▸ d)
  refine ⟨⟨q.symm.mono_right z,fun i d ↦ by rw [same i d]; exact (s i).1,?_⟩,
    Y,⟨fun _ _ _ a b ↦ f (p _ _ a).2 (p _ _ b).2,?_,?_⟩,e,q,o⟩
  · intro i a j b r m n
    rw [same i a] at m
    rw [same j b] at n
    exact f m n
  · rw [e]
    exact union_subset_union z Subset.rfl
  exact fun i ↦ ⟨fun d ↦ by rw [o _ d]; exact (s i).1,fun d ↦ by simp [Y,d]⟩

lemma add (b : Allowed C D P Z) (y : Witness (rest C D) (Z ∪ Items P D) Y) :
    ∃ X, Witness (pinned C D P) Z X ∧ Free Y = Free X ∪ Items P D ∧
      Disjoint (Free X) (Items P D) ∧ ∀ i ∉ D, X i = Y i := by
  classical
  obtain ⟨d,t,l⟩ := b
  obtain ⟨f,w,u'⟩ := y
  let X i := if i ∈ D then P i else Y i
  have a (i) (b : i ∈ D) : X i = P i := by simp [X,b]
  have r (i) (b : i ∉ D) : X i = Y i := by simp [X,b]
  have p (i) (x) (e : x ∈ X i) : (i ∈ D ∧ x ∈ P i) ∨ x ∈ Y i := by
    by_cases v : i ∈ D
    · exact Or.inl ⟨v,by rwa [a i v] at e⟩
    exact Or.inr (by rwa [r i v] at e)
  refine ⟨X,⟨?_,?_,?_⟩,?_,?_,r⟩
  · intro i j x v g
    rcases p _ _ v with ⟨b,m⟩|m <;> rcases p _ _ g with ⟨c,n⟩|n
    · exact l i b j c x m n
    · exact False.elim (w (Or.inr ⟨i,b,m⟩) j n)
    · exact False.elim (w (Or.inr ⟨j,c,n⟩) i m)
    exact f m n
  · intro x v i g
    rcases p _ _ g with ⟨b,m⟩|m
    · exact disjoint_left.mp d ⟨_,b,m⟩ v
    exact w (Or.inl v) i m
  · refine fun i ↦ ⟨?_,a i⟩
    by_cases e : i ∈ D
    · rw [a _ e]; exact t i e
    rw [r _ e]; exact (u' i).1 e
  · ext x
    constructor
    · intro g
      by_cases b : x ∈ Items P D
      · exact Or.inr b
      left
      intro i z
      rcases p _ _ z with ⟨h,u⟩|m
      · exact b ⟨_,h,u⟩
      exact g i m
    rintro (g|g) i v
    · have e : i ∉ D := fun b ↦ by rw [(u' i).2 b] at v; exact v
      exact g i (by rwa [r _ e])
    exact w (Or.inr g) i v
  rw [disjoint_left]
  rintro x g ⟨i,b,m⟩
  exact g i (by rwa [a _ b])

variable [Finite G]

theorem pinned_iff :
    Fits (pinned C D P) Z s ↔ Allowed C D P Z ∧
      Fits (rest C D) (Z ∪ Items P D) (s + (Items P D).ncard) := by
  constructor
  · rintro ⟨X,x,l⟩
    obtain ⟨a,Y,y,e,d,_⟩ := remove x
    exact ⟨a,Y,y,by rw [e,ncard_union_eq d]; omega⟩
  rintro ⟨a,Y,y,l⟩
  obtain ⟨X,x,e,d,_⟩ := add a y
  rw [e,ncard_union_eq d] at l
  exact ⟨X,x,by omega⟩

theorem pinned_exact :
    Exact (pinned C D P) Z s ↔ Allowed C D P Z ∧
      Exact (rest C D) (Z ∪ Items P D) (s + (Items P D).ncard) := by
  constructor
  · rintro ⟨X,x,l⟩
    obtain ⟨a,Y,y,e,d,_⟩ := remove x
    exact ⟨a,Y,y,by rw [e,ncard_union_eq d,l]⟩
  rintro ⟨a,Y,y,l⟩
  obtain ⟨X,x,e,d,_⟩ := add a y
  rw [e,ncard_union_eq d] at l
  exact ⟨X,x,by omega⟩

end FairMany.Domain
