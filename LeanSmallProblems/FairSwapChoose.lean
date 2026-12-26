module

public import LeanSmallProblems.FairSwapCount

/-! A utility-independent switching theorem. Either both sides get a
prescribed part of the opposite large package, or the first side gets
a strict superset of its benchmark instead. -/
@[expose] public section
namespace FairMany.Swap
open Set Growing

lemma two_sets {I : Type*} [Finite I] {A B : Set I} {u v : ℕ}
    (a : u ≤ A.ncard) (b : v ≤ B.ncard) (c : u + v ≤ (A ∪ B).ncard) :
    ∃ S ⊆ A, ∃ T ⊆ B, Disjoint S T ∧ S.ncard = u ∧ T.ncard = v := by
  by_cases h : u ≤ (A \ B).ncard
  · obtain ⟨S,s,p⟩ := exists_subset_card_eq h
    obtain ⟨T,t,q⟩ := exists_subset_card_eq b
    exact ⟨S,s.trans sdiff_subset,T,t,disjoint_left.mpr fun _ x y ↦ (s x).2 (t y),p,q⟩
  obtain ⟨S,s,d,p⟩ := exists_subsuperset_card_eq
    (show A \ B ⊆ A from sdiff_subset) (le_of_not_ge h) a
  have r : A ∪ B ⊆ S ∪ (B \ S) := by
    intro x e
    by_cases f : x ∈ S
    · exact .inl f
    exact .inr ⟨e.elim (fun a ↦ by_contradiction fun z ↦ f (s ⟨a,z⟩)) id,f⟩
  have g := (c.trans (ncard_le_ncard r)).trans (ncard_union_le _ _)
  obtain ⟨T,t,q⟩ := exists_subset_card_eq (show v ≤ (B \ S).ncard by omega)
  exact ⟨S,d,T,t.trans sdiff_subset,disjoint_left.mpr fun _ x y ↦ (t y).2 x,p,q⟩

variable {I G : Type*} {X Y : I → Set G} {S : Set I} {f : I → I}
  {i j : I} {s t : ℕ}

def goal (X Y : I → Set G) (i j : I) (s t : ℕ) :=
  ∃ W, Feasible W ∧ ((W i ⊆ Y j ∧ (W i).ncard = t) ∨ Y i ⊂ W i) ∧
    W j ⊆ X i ∧ (W j).ncard = s ∧ ∀ l ∈ others i j, W l = X l ∨ W l = Y l

variable [Finite I] [Finite G]

lemma Data.enough (d : Data X Y i j s t) (h : Grouping X Y (others i j) univ f)
    (hs : 0 < s) (w : (X i ∩ Y j).ncard < t)
    (total : s + t ≤
      (marks X f (others i j) (Y j) ∪ marks Y f (others i j) (X i)).ncard +
        (X i ∩ Y j).ncard + (X i ∩ Y i).ncard) : goal X Y i j s t := by
  let A := marks X f (others i j) (Y j)
  let B := marks Y f (others i j) (X i)
  let P := others i j
  obtain ⟨a,b⟩ := d.sides h
  change s + t ≤ A.ncard + _ + 1 at a
  change s + t ≤ B.ncard + _ + 1 at b
  change s + t ≤ (A ∪ B).ncard + _ + _ at total
  have := ncard_le_ncard (show A ⊆ A ∪ B from subset_union_left)
  obtain ⟨U,u,V,v,g,cu,cv⟩ := two_sets (A := A) (B := B)
    (show t - (X i ∩ Y j).ncard ≤ A.ncard by omega)
    (show s - (X i ∩ Y i).ncard ≤ B.ncard by omega) (by omega)
  have l := count_left d.x d.y (off_left i j) (off_right i j) u
  have r := count_right d.x d.y (off_left i j) (off_right i j) d.ne v g
  obtain ⟨L,z,cl⟩ := exists_subset_card_eq
    (show t ≤ (Y j \ busy X Y f P U).ncard from le_trans (by omega) l)
  obtain ⟨R,e,cr⟩ := exists_subset_card_eq
    (show s ≤ ((X i \ Y j) \ busy X Y f P U).ncard from le_trans (by omega) r)
  have apart : Disjoint L R := disjoint_left.mpr fun _ x y ↦ (e y).1.2 (z x).1
  obtain ⟨W,p,y,q,q'⟩ := splice (S := U) d.x d.y d.ne h apart
    (disjoint_left.mpr fun _ x ↦ (z x).2) (disjoint_left.mpr fun _ x ↦ (e x).2)
  exact ⟨W,p,.inl ⟨by rw [y]; exact z.trans sdiff_subset,by rwa [y]⟩,
    by rw [q]; exact e.trans (sdiff_subset.trans sdiff_subset),by rwa [q],q'⟩

/-- When the joint count is one short, keep the X allocation on all
marked components. This frees both the entire first large bundle and
the benchmark Y i. -/
lemma Data.short (d : Data X Y i j s t) (h : Grouping X Y (others i j) univ f)
    (hs : s < (X i).ncard)
    (scarce :
      (marks X f (others i j) (Y j) ∪ marks Y f (others i j) (X i)).ncard +
        (X i ∩ Y j).ncard + (X i ∩ Y i).ncard < s + t) : goal X Y i j s t := by
  let U := marks X f (others i j) (Y j) ∪ marks Y f (others i j) (X i)
  let P := others i j
  have c := (d.sides h).1
  have a : marks X f P (Y j) ⊆ U := subset_union_left
  have b : marks Y f P (X i) ⊆ U := subset_union_right
  have z := ncard_le_ncard a
  change s + t ≤ (marks X f P (Y j)).ncard + _ + 1 at c
  change U.ncard + _ + _ < s + t at scarce
  have sep : Disjoint (X i) (Y i) := disjoint_left.mpr fun x u v ↦ by
    have r := (ncard_pos (s := X i ∩ Y i) (by toFinite_tac)).mpr ⟨x,u,v⟩
    omega
  have old : Disjoint (Y i) (Items X (zone f P U)) := disjoint_left.mpr fun x u v ↦ by
    have r := d.extra h a u v
    omega
  have openA : Disjoint (X i) (busy X Y f P Uᶜ) := by
    rw [busy,compl_compl]
    apply disjoint_left.mpr
    rintro x u (⟨l,g,v⟩|⟨l,g,v⟩)
    · exact ((other (i := i) (j := j) l).mp g.1).1 (d.x v u)
    exact g.2 (b ⟨l,⟨g.1,x,v,u⟩,rfl⟩)
  have openD : Disjoint (Y i) (busy X Y f P Uᶜ) := by
    rw [busy,compl_compl]
    exact disjoint_union_right.mpr ⟨old,disjoint_left.mpr fun _ r v ↦
      apart d.y (show i ∉ zone f P Uᶜ from fun u ↦ off_left i j u.1) v r⟩
  obtain ⟨R,e,cr⟩ := exists_subset_card_eq hs.le
  obtain ⟨x,u,v⟩ := not_subset.mp (show ¬ X i ⊆ R from fun a ↦
    hs.not_ge ((ncard_le_ncard a).trans cr.le))
  have apart : Disjoint (insert x (Y i)) R := by
    rw [disjoint_left]
    rintro y (rfl|p) q
    · exact v q
    exact disjoint_left.mp sep (e q) p
  have free : Disjoint (insert x (Y i)) (busy X Y f P Uᶜ) := by
    rw [disjoint_left]
    rintro y (rfl|p)
    · exact disjoint_left.mp openA u
    exact disjoint_left.mp openD p
  obtain ⟨W,p,y,q,t'⟩ := splice d.x d.y d.ne h apart free (openA.mono_left e)
  exact ⟨W,p,.inr (by rw [y]; exact ssubset_insert (disjoint_left.mp sep u)),
    by rwa [q],by rwa [q],t'⟩

theorem Data.choose (d : Data X Y i j s t) (hs : 0 < s) (c : s < (X i).ncard)
    (w : (X i ∩ Y j).ncard < t) : goal X Y i j s t := by
  obtain ⟨f,h⟩ := group d.x d.y (others i j) univ
  by_cases a : s + t ≤
      (marks X f (others i j) (Y j) ∪ marks Y f (others i j) (X i)).ncard +
        (X i ∩ Y j).ncard + (X i ∩ Y i).ncard
  · exact d.enough h hs w a
  exact d.short h c (lt_of_not_ge a)

end FairMany.Swap
