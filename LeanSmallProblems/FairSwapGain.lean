module

public import LeanSmallProblems.FairSwapChoose

/-! Two different allocations, two different benchmarks. When each
side strictly wants every sufficiently large part of the other's big
bundle, both benchmarks can be beaten simultaneously by splicing.
No other participant must accept a third bundle. -/
@[expose] public section
namespace FairMany.Swap
open Set Growing

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {X Y W : I → Set G} {A B : Set G} {i j : I} {s t : ℕ}

def wants (v : Set G → R) (C A : Set G) (s : ℕ) :=
  ∀ D ⊆ A, D.ncard = s → v C < v D

def gain (u : I → Set G → R) (i j : I) (X Y : I → Set G) :=
  ∃ W, Feasible W ∧ u i (Y i) < u i (W i) ∧ u j (X j) < u j (W j) ∧
    ∀ l ∈ others i j, W l = X l ∨ W l = Y l

lemma gain.flip (g : gain u i j X Y) : gain u j i Y X := by
  obtain ⟨W,f,a,b,r⟩ := g
  exact ⟨W,f,b,a,fun l h ↦ (r l (by rwa [other_comm])).symm⟩

lemma repack (p : Feasible X) (n : i ≠ j) (d : Disjoint A B)
    (a : A ⊆ X i ∪ X j) (b : B ⊆ X i ∪ X j)
    (v : u i (Y i) < u i A) (r : u j (X j) < u j B) :
    gain u i j X Y := by
  classical
  let W l := if l = i then A else if l = j then B else X l
  have off (l) (h : l ≠ i) (m : l ≠ j) : Disjoint (X l) (X i ∪ X j) :=
    disjoint_left.mpr fun _ z w ↦ w.elim (fun g ↦ h (p z g)) (fun g ↦ m (p z g))
  refine ⟨W,?_,by simpa [W] using v,by simpa [W,n.symm] using r,?_⟩
  · intro l q x z w
    unfold W at z w
    split_ifs at z w
    all_goals first
      | solve | grind
      | exact p z w
  intro l e
  rw [other] at e
  exact .inl (by simp [W,e.1,e.2])

lemma proper (hu : ∀ i, StrictMono (u i)) (p : Feasible X) (n : i ≠ j)
    (stop : ¬ gain u i j X Y) (a : A ⊂ X i) : u i A ≤ u i (Y i) := by
  obtain ⟨x,e,g⟩ := not_subset.mp a.2
  have out : x ∉ X j := fun z ↦ n (p e z)
  have d : Disjoint A (insert x (X j)) := disjoint_left.mpr fun l v w ↦
    (mem_insert_iff.mp w).elim (fun z ↦ g (z ▸ v)) (fun t ↦ n (p (a.1 v) t))
  exact le_of_not_gt fun z ↦ stop (repack p n d (a.1.trans subset_union_left)
    (insert_subset (.inl e) subset_union_right) z (hu j (ssubset_insert out)))

variable [Finite G]

lemma benchmark (hu : ∀ i, StrictMono (u i)) (p : Feasible X) (q : Feasible Y)
    (n : i ≠ j) (stop : ¬ gain u i j X Y)
    (hs : s < (X i).ncard) (ht : t < (Y j).ncard)
    (l : wants (u j) (X j) (X i) s) (r : wants (u i) (Y i) (Y j) t) :
    (X j \ Y j).Nonempty := by
  by_contra! e
  have sub := sdiff_eq_empty.mp e
  by_cases c : t ≤ (X j).ncard
  · obtain ⟨A,a,v⟩ := exists_subset_card_eq c
    obtain ⟨B,b,z⟩ := exists_subset_card_eq hs.le
    have d : Disjoint A B := disjoint_left.mpr fun _ x y ↦ n (p (b y) (a x))
    exact stop (repack p n d (a.trans subset_union_right) (b.trans subset_union_left)
      (r A (a.trans sub) v) (l B b z))
  obtain ⟨D,a,b,f⟩ := exists_subsuperset_card_eq sub (le_of_not_ge c) ht.le
  have z : X j ⊂ D := ⟨a,fun v ↦ c (f ▸ ncard_le_ncard v)⟩
  have g : D ⊂ Y j := ⟨b,fun v ↦ ht.not_ge ((ncard_le_ncard v).trans f.le)⟩
  exact (hu j z).not_ge (proper hu q n.symm (fun v ↦ stop v.flip) g)

lemma overlap (hu : ∀ i, StrictMono (u i)) (p : Feasible X) (q : Feasible Y)
    (n : i ≠ j) (stop : ¬ gain u i j X Y)
    (hs : s < (X i).ncard) (ht : t < (Y j).ncard)
    (l : wants (u j) (X j) (X i) s) (r : wants (u i) (Y i) (Y j) t) :
    (X i ∩ Y j).ncard < t := by
  apply lt_of_not_ge
  intro c
  obtain ⟨A,a,v⟩ := exists_subset_card_eq c
  have b := a.trans inter_subset_left
  have z : X i ⊆ A := by_contradiction fun h ↦ (r A (a.trans inter_subset_right) v).not_ge
    (proper hu p n stop ⟨b,h⟩)
  have m := (ncard_le_ncard z).trans v.le
  obtain ⟨B,g,e⟩ := exists_subset_card_eq hs.le
  have d : B ⊂ Y j := ⟨g.trans (z.trans (a.trans inter_subset_right)),fun t ↦ by
    have := ncard_le_ncard t
    omega⟩
  exact (l B g e).not_ge (proper hu q n.symm (fun v ↦ stop v.flip) d)

variable [Finite I]

/-- Works also for partial allocations and unequal thresholds. -/
theorem upgrade (hu : ∀ i, StrictMono (u i)) (p : Feasible X) (q : Feasible Y)
    (n : i ≠ j) (x : ∀ l ∈ others i j, (X l).Nonempty) (y : ∀ l ∈ others i j, (Y l).Nonempty)
    (budget : Nat.card G + s + t ≤ Nat.card I + (X i).ncard + (Y j).ncard)
    (pos : 0 < s) (hs : s < (X i).ncard) (ht : t < (Y j).ncard)
    (l : wants (u j) (X j) (X i) s) (r : wants (u i) (Y i) (Y j) t) :
    gain u i j X Y := by
  by_contra stop
  have d : Data X Y i j s t :=
    ⟨n,p,q,x,y,benchmark hu p q n stop hs ht l r,
      benchmark hu q p n.symm (fun h ↦ stop h.flip) ht hs r l,budget⟩
  obtain ⟨W,w,a,b,e,v⟩ := d.choose pos hs (overlap hu p q n stop hs ht l r)
  exact stop ⟨W,w,a.elim (fun h ↦ r _ h.1 h.2) (fun g ↦ hu i g),l _ b e,v⟩

end FairMany.Swap
