module

public import LeanSmallProblems.FairAxisSpare

/-! Actual strict claims under local sufficient sizes. The floor
need not bound any singleton from above. -/
@[expose] public section
namespace FairMany.Axis
open Set Growing Front Raise Ceiling Margin

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X Y W : I → Set G} {i j p q : I} {S T D : Set I}
  {h b k : ℕ} {A B : Set G} {a : G}

variable [Finite G]

theorem divide (hu : ∀ i, StrictMono (u i)) (f : Feasible X)
    (m : Meets u F X) (c : Enough u F i (k + 1)) (g : 0 < (X q).ncard)
    (t : Scale.Claim u X k q i A) :
    ∃ Y, Feasible Y ∧ Meets u F Y ∧ Y q = A ∧ (Y i).ncard = k + (X q).ncard ∧
      (∀ l, l ≠ i → u l (X l) ≤ u l (Y l)) ∧
      ∀ l, l ≠ i → l ≠ q → Y l = X l := by
  have e := t.ne hu
  have d := t.sub.trans (subset_union_right (s := X q))
  obtain ⟨Y,y,l,r,o⟩ := split_stock f e d
  have s := ncard_sdiff_add_ncard_of_subset d
  rw [← r,ncard_union_eq (disjoint_left.mpr fun _ a b ↦ e (f a b))] at s
  have b := t.count
  have v (j) (n : j ≠ i) : u j (X j) ≤ u j (Y j) := by
    by_cases a : j = q
    · rw [a,l]; exact t.want.le
    rw [o j a n]
  refine ⟨Y,y,?_,l,by omega,v,fun j h b ↦ o j b h⟩
  intro j
  by_cases a : j = i
  · rw [a]
    exact c.le hu ⟨Y,y,Subset.rfl,fun l d ↦ (m l).trans (v l d)⟩ (by omega)
  exact (m j).trans (v j a)

theorem strict_owner (hu : ∀ i, StrictMono (u i)) (po : Efficient u X)
    (f : Feasible X) (m : Meets u F X) (c : Enough u F i (k + 1))
    (g : 0 < (X q).ncard) (t : Scale.Claim u X k q i A) :
    u i (F i) < u i (X i) := by
  obtain ⟨Y,y,w,l,_,v,_⟩ := divide hu f m c g t
  by_contra! b
  have z : Meets u X Y := by
    intro j
    by_cases a : j = i
    · rw [a]; exact b.trans (w i)
    exact v _ a
  have := po Y y z q
  rw [l] at this
  exact t.want.not_ge this

theorem owner (hu : ∀ i, StrictMono (u i)) (po : Efficient u X)
    (f : Feasible X) (m : Meets u F X) (c : Enough u F i (k + 1))
    (v : ∀ l, u l ∅ < u l (F l)) (e : Fails u X k (X i)) :
    u i (F i) < u i (X i) := by
  obtain ⟨_,_,t⟩ := bad_claim hu e
  exact strict_owner hu po f m c (size_pos v m _) t

variable [Finite I]

lemma bound (z : Limit u F h) (hu : ∀ i, StrictMono (u i))
    (x : Camp u F h S X) (c : Enough u F i b) : (X i).ncard ≤ b + 1 := by
  by_contra! e
  obtain ⟨A,s,t⟩ := exists_subset_card_eq (show b ≤ (X i).ncard by omega)
  have d : A ⊂ X i := ⟨s,fun v ↦ by have := ncard_le_ncard v; omega⟩
  have := (x.trim z hu d (c A t (x.holds s))).2.2.1
  omega

theorem path (z : Limit u F h) (hu : ∀ i, StrictMono (u i))
    (x : Camp u F h S X) (v : ∀ l, u l ∅ < u l (F l))
    (o : high u F X ⊆ D) (t : q ∈ Reach u F (offer X D) p)
    (d : i ∈ D) (c : Enough u F i (k + 1)) (hk : 0 < k)
    (a : Scale.Claim u X k q i A) : p ≠ i ∧ units u F p (X p) ≤ 1 := by
  have g := (x.pay q).trans_lt a.want
  have s := Walk.route z hu x v o t d c a.sub g.le
  have e := a.count
  have l : 0 < A.ncard := by
    apply (ncard_pos (by toFinite_tac)).mpr
    by_contra! empty
    rw [empty] at g
    exact g.not_ge (v q).le
  have r : (X i).ncard ≤ units u F i (X i) + 1 := by
    unfold units; split <;> omega
  have n : p ≠ i := by
    rintro rfl
    have y := s.1 rfl
    rw [units_hi g] at y
    omega
  have y := s.2 n
  rw [units_hi g] at y
  exact ⟨n,by omega⟩

lemma cheap (z : Limit u F h) (hu : ∀ i, StrictMono (u i))
    (x : Camp u F h S X) (v : ∀ l, u l ∅ < u l (F l))
    (c : Enough u F i (k + 1)) (hk : 0 < k) (a : Scale.Claim u X k q i A) :
    units u F q (X q) ≤ 1 :=
  (path z hu x v (subset_univ _) (root_mem _ _ _ q) (mem_univ i) c hk a).2

end FairMany.Axis
