module

public import LeanSmallProblems.FairPoolRank

/-! Two kinds of pairs that cannot reduce their total size even with
unlimited access to common items. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G : Type*} [Finite G] {k : ℕ} (P : PairBlock G k)
  {C A B X Y : Set G} {i : Bool}

omit [Finite G] in
lemma from_view {t : Set G} (h : t ⊆ P.M) (m : t ⊆ P.view C A) : t ⊆ A := by
  have s := subset_inter m h
  rw [P.view_private] at s
  exact s.trans inter_subset_left

omit [Finite G] in
lemma view_count (C A : Set G) (i : Bool) : P.count i (P.view C A) = P.count i A := by
  have eq : P.view C A ∩ P.T i = A ∩ P.T i := by
    have s : P.T i ⊆ P.M := sdiff_subset
    exact Subset.antisymm (subset_inter
      (P.from_view (inter_subset_right.trans s) inter_subset_left) inter_subset_right)
      (inter_subset_inter (P.view_sub _ _) Subset.rfl)
  rw [count,eq,count]

omit [Finite G] in
lemma high_raw (h : 4 ≤ P.rank C i A) : 4 ≤ P.level i A := by
  by_cases t : 5 ≤ P.rank C i A
  · have a := P.from_view sdiff_subset (P.level_five t)
    rw [P.top i a]; decide
  have m := P.level_four (show P.level i (P.view C A) = 4 by change P.rank C i A = 4; omega)
  rw [P.view_count] at m
  exact P.high i m

lemma high_three (z : P.z ∈ C) (sep : Disjoint P.M C) (i : Bool)
    (d : Disjoint X Y) (h : 4 ≤ P.rank C i X) (t : 3 ≤ P.rank C (!i) Y) :
    P.localSize Y ≤ k + 1 ∧ P.rank C (!i) Y = 3 ∧ 4 * k + 4 ≤ X.ncard + Y.ncard := by
  have raw := P.high_raw h
  have top : 5 ≤ P.level i X := by
    by_contra! no
    have big := P.level_four (show P.level i X = 4 by omega)
    by_cases u : 4 ≤ P.rank C (!i) Y
    · have r := P.high_raw u
      have lt := P.below_top (!i) (A := Y) (fun e ↦ by
        rw [Bool.not_not] at e
        exact raw.not_gt (P.no_top d.symm e))
      have := P.level_four (show P.level (!i) Y = 4 by omega)
      have c := (P.capacity i d).trans (ncard_inter_le_ncard_left _ _)
      rw [P.size] at c
      omega
    have w := (insert_subset_iff.mp (P.level_three (show P.level (!i) (P.view C Y) = 3 from
      le_antisymm (by change P.rank C (!i) Y ≤ 3; omega) t))).2
    have low := P.other (!i) (P.from_view (P.sub _) w) d.symm
    rw [Bool.not_not] at low
    omega
  have T := P.level_five top
  have low : P.rank C (!i) Y < 4 := lt_of_not_ge fun q ↦
    (P.no_top d T).not_ge (P.high_raw q)
  have eq : P.rank C (!i) Y = 3 := by omega
  obtain ⟨hit,w⟩ := insert_subset_iff.mp (P.level_three eq)
  obtain ⟨x,xy,xc⟩ := (P.view_token z).mp hit
  have l : (P.T (!i)).ncard ≤ P.localSize X := ncard_le_ncard fun _ e ↦ ⟨T e,e.1⟩
  have r : (P.W (!i)).ncard ≤ P.localSize Y :=
    ncard_le_ncard fun _ e ↦ ⟨P.from_view (P.sub _) w e,P.sub _ e⟩
  have cost : P.localSize Y < Y.ncard := ncard_lt_ncard
    ⟨inter_subset_left,fun e ↦ disjoint_left.mp sep (e xy).2 xc⟩
  rw [P.t_size] at l
  rw [P.small] at r
  have := P.private_cap d
  have := P.local_le X
  exact ⟨by omega,eq,by omega⟩

def Rigid (C A B : Set G) : Prop :=
  ∀ ⦃X Y⦄, Disjoint X Y → P.pooled C true A ≤ P.pooled C true X →
    P.pooled C false B ≤ P.pooled C false Y →
    A.ncard + B.ncard ≤ X.ncard + Y.ncard ∧ (A.ncard + B.ncard = X.ncard + Y.ncard →
      P.pooled C true X = P.pooled C true A ∧ P.pooled C false Y = P.pooled C false B)

omit [Finite G] in
lemma tied_rigid (p : P.pooled C true A ≤ P.pooled C true X)
    (q : P.pooled C false B ≤ P.pooled C false Y)
    (l : P.rank C true A = P.rank C true X) (r : P.rank C false B = P.rank C false Y)
    (a : P.localSize A = P.localSize X) (b : P.localSize B = P.localSize Y) :
    A.ncard + B.ncard ≤ X.ncard + Y.ncard ∧ (A.ncard + B.ncard = X.ncard + Y.ncard →
      P.pooled C true X = P.pooled C true A ∧ P.pooled C false Y = P.pooled C false B) := by
  have := (P.local_tie p l).2 a
  have := (P.local_tie q r).2 b
  refine ⟨by omega,fun _ ↦ ?_⟩
  unfold pooled
  rw [l,r,a,b,show A.ncard = X.ncard by omega,show B.ncard = Y.ncard by omega]
  exact ⟨rfl,rfl⟩

lemma locked (z : P.z ∈ C) (sep : Disjoint P.M C)
    (l : P.rank C true A = 3) (r : P.rank C false B = 3)
    (a : k + 1 < P.localSize A) (b : k + 1 < P.localSize B)
    (d : Disjoint X Y) (p : P.pooled C true A ≤ P.pooled C true X)
    (q : P.pooled C false B ≤ P.pooled C false Y) :
    P.rank C true X = 3 ∧ P.rank C false Y = 3 := by
  have u := l.ge.trans (P.rank_le p)
  have v := r.ge.trans (P.rank_le q)
  have lx : P.rank C true X = 3 := by
    by_contra n
    obtain ⟨t,m,_⟩ := P.high_three z sep true d (by omega) v
    have := (P.local_tie q (r.trans m.symm)).1
    omega
  have cl := (P.local_tie p (l.trans lx.symm)).1
  have ry : P.rank C false Y = 3 := by
    by_contra n
    have := (P.high_three z sep false d.symm (by omega) u).1
    omega
  exact ⟨lx,ry⟩

lemma double_rigid (z : P.z ∈ C) (sep : Disjoint P.M C)
    (l : P.rank C true A = 3) (r : P.rank C false B = 3)
    (a : k + 1 < P.localSize A) (b : k + 1 < P.localSize B)
    (full : P.localSize A + P.localSize B = 4 * k + 3) : P.Rigid C A B := by
  intro X Y d p q
  obtain ⟨lx,ry⟩ := P.locked z sep l r a b d p q
  have cl := (P.local_tie p (l.trans lx.symm)).1
  have cr := (P.local_tie q (r.trans ry.symm)).1
  have := P.private_cap d
  exact P.tied_rigid p q (l.trans lx.symm) (r.trans ry.symm) (by omega) (by omega)

lemma ordinary_rigid (z : P.z ∈ C) (sep : Disjoint P.M C)
    (l : P.rank C true A = 4) (r : P.rank C false B = 2)
    (a : P.localSize A = 2 * k + 2) (b : P.localSize B = 2 * k + 1)
    (full : A.ncard + B.ncard = 4 * k + 3) : P.Rigid C A B := by
  intro X Y d p q
  have u := l.ge.trans (P.rank_le p)
  have v := r.ge.trans (P.rank_le q)
  by_cases h : 3 ≤ P.rank C false Y
  · have := (P.high_three z sep true d u h).2.2
    exact ⟨by omega,fun e ↦ by omega⟩
  have m := (P.reach_middle false (by exact lt_of_not_ge h) v).1
  have y := P.middle false (A := Y) ⟨P.from_view (P.sub _) m.1,
    by rw [← P.view_count C]; exact m.2⟩
  rcases (P.high_cost d (P.high_raw u) (by omega)).2 y with ⟨_,t⟩|⟨e,_,c,s⟩
  · exact ⟨by omega,fun eq ↦ by omega⟩
  have top : P.rank C true X < 5 := by
    by_contra! t
    have := P.top true (P.from_view sdiff_subset (P.level_five t))
    omega
  exact P.tied_rigid p q (by omega) (by omega) (a.trans c.symm) (b.trans s.symm)

theorem rigid_efficient {I : Type*} [Finite I] {D : I → PairBlock G k}
    {Z : I × Bool → Set G} (p : Partitioned Z)
    (h : ∀ i, (D i).Rigid C (Z (i, true)) (Z (i, false))) :
    Efficient (exchangeable D C) Z := by
  classical
  let := Fintype.ofFinite I
  intro W f w
  have t (i) := h i (pair_dis f i) (w (i,true)) (w (i,false))
  have lower (i) : mass Z i ≤ mass W i := (t i).1
  have full : (⋃ i, Z i) = univ := eq_univ_of_forall fun x ↦ mem_iUnion.mpr (p.2 x)
  have eq : ∑ i, mass Z i = ∑ i, mass W i := by
    refine le_antisymm (Finset.sum_le_sum fun i _ ↦ lower i) ?_
    rw [total p.1,total f,full]
    exact ncard_le_ncard (subset_univ _)
  rintro ⟨g,i⟩
  have same := (t g).2 ((Finset.sum_eq_sum_iff_of_le
    (fun j _ ↦ lower j)).mp eq g (Finset.mem_univ g))
  cases i
  · exact same.2.le
  exact same.1.le

end FairMany.PairBlock
