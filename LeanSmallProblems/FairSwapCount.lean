module

public import LeanSmallProblems.FairSwapMix

/-! Counting the two kinds of marked components and their union.
The parameter s is the number of goods requested from X i and t
the number requested from Y j. No utilities are used here. -/
@[expose] public section
namespace FairMany.Swap
open Set Growing

variable {I G : Type*} {X Y : I → Set G} {S : Set I} {f : I → I}
  {i j : I} {s t : ℕ} {x c : G}

structure Data (X Y : I → Set G) (i j : I) (s t : ℕ) : Prop where
  ne : i ≠ j
  x : Feasible X
  y : Feasible Y
  left : ∀ l ∈ others i j, (X l).Nonempty
  right : ∀ l ∈ others i j, (Y l).Nonempty
  first : (X j \ Y j).Nonempty
  second : (Y i \ X i).Nonempty
  mass : Nat.card G + s + t ≤ Nat.card I + (X i).ncard + (Y j).ncard

lemma other_comm (i j : I) : others i j = others j i := by rw [others,others,pair_comm]
@[simp] lemma off_left (i j : I) : i ∉ others i j := by simp [others]
@[simp] lemma off_right (i j : I) : j ∉ others i j := by simp [others]

lemma Data.flip (d : Data X Y i j s t) : Data Y X j i t s :=
  ⟨d.ne.symm,d.y,d.x,other_comm i j ▸ d.right,other_comm i j ▸ d.left,
    d.second,d.first,by have := d.mass; omega⟩

lemma Data.first_free (d : Data X Y i j s t) (a : c ∈ X j \ Y j) :
    c ∉ X i ∪ Y j ∧ c ∉ charged X Y f (others i j) S := by
  refine ⟨fun z ↦ z.elim (fun v ↦ d.ne (d.x v a.1)) a.2,?_⟩
  exact fun e ↦ apart d.x (off_right _ _) (cost_old e) a.1

lemma Data.low (d : Data X Y i j s t) (a : marks X f (others i j) (Y j) ⊆ S) :
    Disjoint (X i ∪ Y j) (charged X Y f (others i j) S) := by
  apply disjoint_left.mpr
  rintro y (p|p) z
  · exact apart d.x (off_left _ _) (cost_old z) p
  exact apart d.y (off_right _ _) (omit_new z a p) p

variable [Finite I] [Finite G]

lemma Data.count (d : Data X Y i j s t) (h : Grouping X Y (others i j) univ f)
    (a : marks X f (others i j) (Y j) ⊆ S) {R : Set G}
    (r : Disjoint R (X i ∪ Y j)) (v : Disjoint R (charged X Y f (others i j) S)) :
    s + t + R.ncard ≤ S.ncard + (X i ∩ Y j).ncard + 2 := by
  have u := ncard_le_card (R ∪ ((X i ∪ Y j) ∪ charged X Y f (others i j) S))
  rw [ncard_union_eq (disjoint_union_right.mpr ⟨r,v⟩),ncard_union_eq (d.low a)] at u
  have z := h.bill d.x d.left S
  have m := ncard_add_ncard_compl ({i,j} : Set I)
  rw [ncard_pair d.ne] at m
  change 2 + (others i j).ncard = Nat.card I at m
  have := ncard_union_add_ncard_inter (X i) (Y j)
  have := d.mass
  omega

lemma Data.side (d : Data X Y i j s t) (h : Grouping X Y (others i j) univ f) :
    s + t ≤ (marks X f (others i j) (Y j)).ncard + (X i ∩ Y j).ncard + 1 := by
  obtain ⟨x,a⟩ := d.first
  have z := d.first_free (f := f) (S := marks X f (others i j) (Y j)) a
  have e := d.count h Subset.rfl (R := {x})
    (disjoint_singleton_left.mpr z.1) (disjoint_singleton_left.mpr z.2)
  rw [ncard_singleton] at e
  omega

lemma Data.sides (d : Data X Y i j s t) (h : Grouping X Y (others i j) univ f) :
    s + t ≤ (marks X f (others i j) (Y j)).ncard + (X i ∩ Y j).ncard + 1 ∧
    s + t ≤ (marks Y f (others i j) (X i)).ncard + (X i ∩ Y j).ncard + 1 := by
  have z := h.flip
  rw [other_comm] at z
  have a := d.flip.side z
  rw [other_comm,inter_comm (Y j),Nat.add_comm t] at a
  exact ⟨d.side h,a⟩

/-- A good from the second benchmark Y i held by an active outsider
on the first side supplies the extra unit missed by the separate bounds. -/
theorem Data.extra (d : Data X Y i j s t) (h : Grouping X Y (others i j) univ f)
    (a : marks X f (others i j) (Y j) ⊆ S) (v : x ∈ Y i) (b : x ∈ Items X (zone f (others i j) S)) :
    s + t ≤ S.ncard + (X i ∩ Y j).ncard := by
  obtain ⟨c,e⟩ := d.first
  obtain ⟨l,⟨o,g⟩,q⟩ := b
  have neq : c ≠ x := fun z ↦ off_right i j (d.x q (z ▸ e.1) ▸ o)
  have y : x ∉ X i ∪ Y j := fun r ↦ r.elim
    (fun u ↦ off_left _ _ (d.x q u ▸ o)) (fun u ↦ d.ne (d.y v u))
  have off : x ∉ Items Y (others i j) := fun m ↦ apart d.y (off_left _ _) m v
  have z := d.first_free (f := f) (S := S) e
  have w := save d.x q g off
  have m := d.count h a (R := {c,x})
    (by
      rw [disjoint_left]
      rintro l (rfl|rfl)
      · exact z.1
      · exact y)
    (by
      rw [disjoint_left]
      rintro l (rfl|rfl)
      · exact z.2
      · exact w)
  rw [ncard_pair neq] at m
  omega

end FairMany.Swap
