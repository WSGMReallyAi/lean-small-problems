module

public import LeanSmallProblems.FairAxisMain

/-! Pricing actual spare items with their identities. A route can use
arbitrary unprotected packages and keeps all initially free items. -/
@[expose] public section
namespace FairMany.Space
open Set Growing Front Raise Ceiling Margin

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y W : I → Set G} {i j p q : I} {S T D : Set I}
  {h b k s r : ℕ} {A B : Set G} {a : G}

def Cap (u : I → Set G → R) (F : I → Set G) (h : ℕ) :=
  ∀ Y, Feasible Y → Meets u F Y → (Free Y).ncard ≤ h

def Room (u : I → Set G → R) (F : I → Set G) (h : ℕ) :=
  ∃ Y, Feasible Y ∧ Meets u F Y ∧ h ≤ (Free Y).ncard

def Gift (u : I → Set G → R) (F : I → Set G) (q : I) (A : Set G) (h : ℕ) :=
  ∃ Y, Feasible Y ∧ Meets u F Y ∧ Y q = A ∧ h ≤ (Free Y).ncard

lemma Cap.lower (l : Cap u F h) (g : Meets u F H) : Cap u H h :=
  fun Y y m ↦ l Y y (fun i ↦ (g i).trans (m i))

lemma Gift.room (a : Gift u F q A h) : Room u F h := by
  obtain ⟨Y,y,g,_,t⟩ := a
  exact ⟨Y,y,g,t⟩

lemma Gift.weaken (a : Gift u F q A h) (e : r ≤ h) : Gift u F q A r := by
  obtain ⟨Y,y,g,w,t⟩ := a
  exact ⟨Y,y,g,w,e.trans t⟩

lemma vacant (X : I → Set G) (q : I) : Disjoint (X q) (Free X) :=
  disjoint_left.mpr fun _ a b ↦ b q a

variable [Finite G]

lemma put (x : Feasible X) (s : A ⊆ X i ∪ Free X)
    (g : ∀ l, l ≠ i → u l (F l) ≤ u l (X l)) (v : u i (F i) ≤ u i A) :
    ∃ Y, Feasible Y ∧ Meets u F Y ∧ Y i = A ∧ (∀ l, l ≠ i → Y l = X l) ∧
      (X i ∪ Free X) \ A ⊆ Free Y ∧
      (X i).ncard + (Free X).ncard ≤ A.ncard + (Free Y).ncard := by
  obtain ⟨Y,y,m,e,o,w⟩ := Axis.put x s g v
  have t := ncard_sdiff_add_ncard_of_subset s
  rw [ncard_union_eq (vacant X i)] at t
  have := ncard_le_ncard w
  exact ⟨Y,y,m,e,o,w,by omega⟩

lemma trim (x : Feasible X) (g : ∀ l, l ≠ i → u l (F l) ≤ u l (X l))
    (c : Enough u F i b) (t : A ⊆ X i) (l : b + A.ncard ≤ (X i).ncard) :
    ∃ Y, Feasible Y ∧ Meets u F Y ∧ (Y i).ncard = b ∧ (∀ j, j ≠ i → Y j = X j) ∧
      A ⊆ Free Y ∧ (X i).ncard + (Free X).ncard ≤ b + (Free Y).ncard := by
  have := ncard_sdiff_add_ncard_of_subset t
  obtain ⟨B,d,e⟩ := exists_subset_card_eq (show b ≤ (X i \ A).ncard by omega)
  have s := d.trans sdiff_subset
  obtain ⟨Y,y,m,r,o,f,z⟩ := put x (s.trans subset_union_left) g
    (c _ e ⟨X,x,s,g⟩)
  rw [e] at z
  exact ⟨Y,y,m,by rw [r,e],o,fun _ a ↦ f ⟨Or.inl (t a),fun h ↦ (d h).2 a⟩,z⟩

lemma Cap.bound (l : Cap u F h) (x : Feasible X)
    (g : ∀ j, j ≠ i → u j (F j) ≤ u j (X j)) (c : Enough u F i b) :
    (X i).ncard ≤ b + h := by
  by_contra! e
  obtain ⟨_,y,m,_,_,_,z⟩ := trim x g c (empty_subset _) (by rw [ncard_empty]; omega)
  have := l _ y m
  omega

lemma from_free (x : Feasible X) (m : Meets u F X) (s : A ⊆ Free X)
    (v : u i (F i) ≤ u i A) : Gift u F i A (X i).ncard := by
  obtain ⟨Y,y,r,g,_,_,t⟩ := put x (s.trans subset_union_right) (fun l _ ↦ m l) v
  have := ncard_le_ncard s
  exact ⟨Y,y,r,g,by omega⟩

variable [Finite I]

omit [Finite G] in
lemma move (v : ∀ l, u l ∅ < u l (F l)) (x : Feasible X) (m : Meets u F X)
    (r : q ∈ Reach u F (offer X D) p) :
    ∃ Y, Feasible Y ∧ Y q = X p ∧ (∀ l, l ≠ q → u l (F l) ≤ u l (Y l)) ∧
      (∀ l ∈ D, p ≠ l → l ≠ q ∧ Y l = X l) ∧ Free X ⊆ Free Y := by
  obtain ⟨f,a,e,g⟩ := Growing.move r
  have step (l) (n : l ≠ q) : l = f l ∨
      (f l ∉ D ∧ u l (F l) ≤ u l (X (f l))) := by
    rcases g l n with p|p
    · exact Or.inl p
    by_cases b : f l ∈ D
    · rw [show offer X D (f l) = ∅ by simp [offer,b]] at p
      exact False.elim ((v l).not_ge p)
    rw [offer_eq X b] at p
    exact Or.inr ⟨b,p⟩
  refine ⟨X ∘ f,fun _ _ _ l r ↦ a (x l r),congrArg X e,?_,?_,fun _ t l ↦ t (f l)⟩
  · intro l d
    rcases step l d with b|b
    · change u l (F l) ≤ u l (X (f l))
      rw [← b]; exact m l
    exact b.2
  intro l d n
  obtain ⟨i,c⟩ := Finite.surjective_of_injective a l
  have b : i ≠ q := fun h ↦ n (e.symm.trans ((congrArg f h.symm).trans c))
  have h : i = l := ((step i b).resolve_right (fun h ↦ h.1 (c.symm ▸ d))).trans c
  subst i
  exact ⟨b,congrArg X c⟩

end FairMany.Space
