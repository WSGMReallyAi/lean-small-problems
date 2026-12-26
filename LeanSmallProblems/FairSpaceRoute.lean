module

public import LeanSmallProblems.FairSpaceMove

/-! Keep any selected part of the original package unused. The
remainder pays the second donor at the prescribed size. -/
@[expose] public section
namespace FairMany.Space
open Set Growing Front Raise Ceiling Margin

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y W : I → Set G} {i j p q : I} {S T D : Set I}
  {h b k s r : ℕ} {A B : Set G} {a : G}

variable [Finite G]

lemma free_split (x : Feasible X) (e : i ≠ j) (d : A ⊆ X j) :
    ∃ Y, Feasible Y ∧ Y i = A ∧ (∀ l, l ≠ i → l ≠ j → Y l = X l) ∧
      X i ⊆ Y j ∧ (Y j).ncard + A.ncard = (X i).ncard + (X j).ncard ∧
      Free X ⊆ Free Y := by
  have s := d.trans (subset_union_right (s := X i))
  obtain ⟨Y,y,l,r,o⟩ := split_stock x e s
  have v := ncard_sdiff_add_ncard_of_subset s
  rw [← r,ncard_union_eq (disjoint_left.mpr fun _ a b ↦ e (x a b))] at v
  refine ⟨Y,y,l,o,?_,v,?_⟩
  · rw [r]
    exact fun _ w ↦ ⟨Or.inl w,fun b ↦ e (x w (d b))⟩
  intro a f p w
  by_cases g : p = i
  · rw [g,l] at w
    exact f j (d w)
  by_cases h : p = j
  · rw [h,r] at w
    exact w.1.elim (f i) (f j)
  rw [o p g h] at w
  exact f p w

theorem fund (x : Feasible X) (m : ∀ l, l ≠ q → u l (F l) ≤ u l (X l))
    (e : q ≠ j) (c : Enough u F j b) (d : A ⊆ X j) (w : u q (F q) ≤ u q A)
    (f : B ⊆ X q) (r : b + B.ncard + A.ncard ≤ (X q).ncard + (X j).ncard) :
    ∃ Y, Feasible Y ∧ Meets u F Y ∧ Y q = A ∧ (Y j).ncard = b ∧ B ⊆ Free Y ∧
      (∀ l, l ≠ q → l ≠ j → Y l = X l) ∧
      (X q).ncard + (X j).ncard + (Free X).ncard ≤ A.ncard + b + (Free Y).ncard := by
  obtain ⟨Z,z,l,o,s,v,a⟩ := free_split x e d
  have h (i) (p : i ≠ j) : u i (F i) ≤ u i (Z i) := by
    by_cases t : i = q
    · rwa [t,l]
    rw [o _ t p]
    exact m _ t
  obtain ⟨Y,y,g,b',t,bf,u'⟩ := trim z h c (f.trans s) (by omega)
  have := ncard_le_ncard a
  exact ⟨Y,y,g,(t _ e).trans l,b',bf,fun i a b ↦ (t i b).trans (o i a b),by omega⟩

variable [Finite I]

theorem route (v : ∀ l, u l ∅ < u l (F l)) (x : Feasible X) (m : Meets u F X)
    (t : q ∈ Reach u F (offer X D) p) (g : j ∈ D)
    (c : Enough u F j b) (d : A ⊆ X j) (w : u q (F q) ≤ u q A)
    (n : p ≠ j) (f : B ⊆ X p)
    (r : b + B.ncard + A.ncard ≤ (X p).ncard + (X j).ncard) :
    ∃ Y, Feasible Y ∧ Meets u F Y ∧ Y q = A ∧ (Y j).ncard = b ∧ B ⊆ Free Y ∧
      (X p).ncard + (X j).ncard + (Free X).ncard ≤ A.ncard + b + (Free Y).ncard := by
  obtain ⟨Z,z,l,y,o,a⟩ := move v x m t
  obtain ⟨e,k⟩ := o _ g n
  obtain ⟨Y,f,u',b',h,t,_,r'⟩ := fund z y e.symm c (A := A) (B := B)
    (by rwa [k]) w (by rwa [l]) (by rwa [l,k])
  rw [l,k] at r'
  have := ncard_le_ncard a
  exact ⟨Y,f,u',b',h,t,by omega⟩

theorem direct (v : ∀ l, u l ∅ < u l (F l)) (x : Feasible X) (m : Meets u F X)
    (t : q ∈ Reach u F (offer X D) p)
    (d : A ⊆ X p ∪ Free X) (w : u q (F q) ≤ u q A) :
    ∃ Y, Feasible Y ∧ Meets u F Y ∧ Y q = A ∧ (X p ∪ Free X) \ A ⊆ Free Y ∧
      (X p).ncard + (Free X).ncard ≤ A.ncard + (Free Y).ncard := by
  obtain ⟨Z,z,l,y,_,a⟩ := move v x m t
  have s : X p ∪ Free X ⊆ Z q ∪ Free Z := by rw [l]; exact union_subset_union Subset.rfl a
  obtain ⟨Y,f,u',b',_,k,r⟩ := put z (d.trans s) y w
  rw [l] at r
  have := ncard_le_ncard a
  exact ⟨Y,f,u',b',(sdiff_subset_sdiff_left s).trans k,by omega⟩

open scoped Classical in
theorem claim (v : ∀ l, u l ∅ < u l (F l)) (x : Feasible X) (m : Meets u F X)
    (t : q ∈ Reach u F (offer X D) p) (g : j ∈ D)
    (c : Enough u F j (k + 1)) (b : p ∈ Big X)
    (a : Scale.Claim u X k q j A) :
    Gift u F q A ((Free X).ncard + if p = j then k else (X p).ncard - 1) := by
  classical
  have w := (m q).trans_lt a.want
  have r := a.count
  by_cases e : p = j
  · subst p
    obtain ⟨Y,y,f,d,_,l⟩ := direct v x m t (a.sub.trans subset_union_left) w.le
    exact ⟨Y,y,f,d,by simp; omega⟩
  have := Axis.two v m b
  obtain ⟨Y,y,f,d,_,_,l⟩ := route v x m t g c a.sub w.le e (empty_subset _)
    (by rw [ncard_empty]; omega)
  exact ⟨Y,y,f,d,by simp [e]; omega⟩

theorem short_claim (v : ∀ l, u l ∅ < u l (F l)) (x : Feasible X) (m : Meets u F X)
    (c : Enough u F j (k + 1)) (h : 0 < k) (s : Short u F q)
    (a : Scale.Claim u X k q j A) : Gift u F q A ((Free X).ncard + 1) := by
  classical
  obtain ⟨p,b,t⟩ := s.seen x m
  have g : j ∈ Big X := by
    have d : 0 < A.ncard := by
      apply (ncard_pos (by toFinite_tac)).mpr
      by_contra! r
      have := a.want
      rw [r] at this
      exact this.not_ge ((v q).le.trans (m q))
    have := a.count
    change (X j).ncard ≠ 1; omega
  apply (claim v x m t g c b a).weaken
  have := Axis.two v m b
  split <;> omega

end FairMany.Space
