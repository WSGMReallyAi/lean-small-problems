module

public import LeanSmallProblems.FairPoolRange

/-! Above the threshold k, even one-sided prescriptions are attainable. -/
@[expose] public section
namespace FairMany.PairBlock
open Set

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {C F A B : Set G}
  [Finite G] (P : PairBlock G k)

lemma single_high (z : P.z ∈ C) (sep : Disjoint P.M C) (i : Bool)
    (h : P.rank C i A = 5) (l : P.rank C (!i) B = 3)
    (full : P.localSize A + P.localSize B = 4 * k + 3)
    {U V : Set G} (d : Disjoint U V) (p : P.pooled C i A ≤ P.pooled C i U)
    (q : P.pooled C (!i) B ≤ P.pooled C (!i) V) :
    P.rank C i A = P.rank C i U ∧ P.rank C (!i) B = P.rank C (!i) V ∧
    P.localSize A = P.localSize U ∧ P.localSize B = P.localSize V := by
  have top := h.ge.trans (P.rank_le p)
  have t : P.rank C i U = 5 := P.top i (P.level_five top)
  have m := (P.high_three z sep i d (by omega) (l.ge.trans (P.rank_le q))).2.1
  have := (P.local_tie p (h.trans t.symm)).1
  have := (P.local_tie q (l.trans m.symm)).1
  have := P.private_cap d
  exact ⟨by omega,by omega,by omega,by omega⟩

lemma one_side (hk : 0 < k) (sep : Disjoint P.M C) (i : Bool)
    (f : F ⊆ C) (pos : F.Nonempty) :
    ∃ A B, Disjoint A B ∧ A ∪ B = P.M ∪ F ∧ A ∩ C = ∅ ∧ B ∩ C = F ∧
      P.rank C i A = 5 ∧ P.rank C (!i) B = 3 ∧
      P.localSize A + P.localSize B = 4 * k + 3 ∧
      P.pooled C i B ≤ P.pooled C i A ∧
      ∃ R ⊆ A, R.ncard ≤ k+1 ∧ P.pooled C (!i) (A \ R) ≤ P.pooled C (!i) B := by
  let A := P.T (!i)
  let B := P.W (!i) ∪ F
  have sub : A ⊆ P.M := sdiff_subset
  have d : Disjoint A B := disjoint_union_right.mpr ⟨disjoint_sdiff_left,
    sep.mono sub f⟩
  have a : A.ncard = 3*k+2 := P.t_size _
  have b : P.localSize B = k+1 := by
    rw [localSize,show B = P.W (!i) ∪ F from rfl,union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.mp (sep.symm.mono_left f),union_empty,
      inter_eq_self_of_subset_left (P.sub _),P.small]
  have h : P.rank C i A = 5 := P.top i (P.view_sub C A)
  have l := P.rank_three hk (!i) (A := B) subset_union_left
    (pos.mono (subset_inter subset_union_right f)) (by omega)
  refine ⟨A,B,d,?_,disjoint_iff_inter_eq_empty.mp (sep.mono_left sub),?_,h,l,?_,?_,?_⟩
  · unfold B A T
    rw [← union_assoc,union_comm _ (P.W _),union_sdiff_cancel (P.sub _)]
  · unfold B
    rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp (sep.mono_left (P.sub _)),
      empty_union,inter_eq_self_of_subset_left f]
  · rw [b,localSize,inter_eq_self_of_subset_left sub,a]; omega
  · have low := P.rank_cross (C := C) hk i d (P.wing' i) (by omega)
    exact (P.rank_gain (by omega)).le
  obtain ⟨R,r,n⟩ := exists_subset_card_eq (s := A) (n := k+1) (by omega)
  have sm := ncard_sdiff_add_ncard_of_subset r
  have small : P.localSize (A \ R) ≤ 2*k+1 := (P.local_le _).trans (by omega)
  have low := P.rank_cross (C := C) hk (!i) (d.symm.mono_right sdiff_subset)
    subset_union_left small
  exact ⟨R,r,n.le,(P.rank_gain (low.trans_eq l.symm)).le⟩

variable {E : I × Bool → Set G} [Finite I] [Nonempty I]

omit [Nonempty I] in
theorem Supply.large (s : Supply D C) (e : Shares C E) (hk : 0 < k) :
    ∃ X, Partitioned X ∧ Efficient (exchangeable D C) X ∧ Kept D C E X ∧
      UniformEF (k+1) (exchangeable D C) X := by
  apply s.assemble e hk
  intro g
  have z := s.mark g
  have sep := s.sep g
  by_cases l : (E (g,true)).Nonempty
  · by_cases r : (E (g,false)).Nonempty
    · obtain ⟨A,B,d,u,x,y,h,p⟩ := (D g).double_split hk z sep (e.inside _) (e.inside _)
        (pair_dis e.unique g) l r
      exact ⟨A,B,d,u,x,y,h.calm (by omega),p⟩
    obtain ⟨A,B,d,u,x,y,h,t,m,w,v⟩ := (D g).one_side hk sep false (e.inside _) l
    rw [not_nonempty_iff_eq_empty.mp r,union_empty]
    refine ⟨B,A,d.symm,(union_comm _ _).trans u,y,x,⟨le_trans (by decide) t.ge,
      le_trans (by decide) h.ge,v,∅,empty_subset _,by simp,by rw [sdiff_empty]; exact w⟩,?_⟩
    intro U V dis p q
    obtain ⟨a,b,c,f⟩ := (D g).single_high z sep false h t m dis.symm q p
    exact (D g).tied_rigid p q b a f c
  rw [not_nonempty_iff_eq_empty.mp l,empty_union]
  by_cases r : (E (g,false)).Nonempty
  · obtain ⟨A,B,d,u,x,y,h,t,m,w,v⟩ := (D g).one_side hk sep true (e.inside _) r
    refine ⟨A,B,d,u,x,y,⟨le_trans (by decide) h.ge,le_trans (by decide) t.ge,
      ⟨∅,empty_subset _,by simp,by rw [sdiff_empty]; exact w⟩,v⟩,?_⟩
    intro U V dis p q
    obtain ⟨a,b,c,f⟩ := (D g).single_high z sep true h t m dis p q
    exact (D g).tied_rigid p q a b c f
  rw [not_nonempty_iff_eq_empty.mp r,union_empty]
  obtain ⟨A,B,d,u,x,y,h,p⟩ := (D g).zero_split hk z sep
  exact ⟨A,B,d,u,x,y,h.calm (by omega),p⟩

theorem Supply.prescribed_iff (s : Supply D C) (e : Shares C E) (hk : 0 < k)
    {l b : ℕ} (hb : 0 < b) :
    (∃ X, Partitioned X ∧ Efficient (exchangeable D C) X ∧ Kept D C E X ∧
      Observers b l X (contours (exchangeable D C) X)) ↔
      (Together E ∧ 0 < l) ∨ k < l := by
  rcases le_or_gt l k with h|h
  · rw [or_iff_left h.not_gt]
    exact s.kept_iff e hk h hb
  obtain ⟨X,p,po,m,f⟩ := s.large e hk
  exact iff_of_true ⟨X,p,po,m,common_observers f h⟩ (.inr h)

end FairMany.PairBlock
