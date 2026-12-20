module

public import LeanSmallProblems.FairPoolCost

/-! Prescribing common items all the way down to individual agents. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G : Type*} [Finite G] {k : ℕ} (P : PairBlock G k)
  {C A B X Y : Set G} {i : Bool}

lemma rank_three (hk : 0 < k) (i : Bool) (w : P.W i ⊆ A)
    (h : (A ∩ C).Nonempty) (sm : P.localSize A ≤ 2 * k + 2) : P.rank C i A = 3 := by
  have u : insert P.z (P.W i) ⊆ P.view C A := by
    unfold view; rw [ite_eq_left h]; exact insert_subset_insert w
  have l := P.token i u
  have size : P.localSize (P.view C A) ≤ 2 * k + 2 := by
    rw [localSize,P.view_private]; exact sm
  have bound := P.level_small hk i size
  have c := ncard_sdiff_add_ncard_of_subset
    (show P.W i ⊆ P.view C A ∩ P.M from
      subset_inter (w.trans (P.view_sub _ _)) (P.sub _))
  rw [P.small,← localSize] at c
  have : P.count i (P.view C A) ≤ ((P.view C A ∩ P.M) \ P.W i).ncard :=
    ncard_le_ncard fun _ t ↦ ⟨⟨t.1,t.2.1⟩,t.2.2⟩
  have := P.below_high i bound (by omega)
  unfold rank
  omega

lemma rank_cross (hk : 0 < k) (i : Bool) (d : Disjoint A B) (w : P.W i ⊆ A)
    (s : P.localSize B ≤ 2 * k + 1) : P.rank C i B < 3 := by
  have h : P.localSize (P.view C B) ≤ 2 * k + 1 := by
    rw [localSize,P.view_private]; exact s
  exact P.below_token i (P.level_low hk i h) fun t ↦
    P.wing_absent d w (P.from_view (P.sub _) ((subset_insert _ _).trans t))

def Comfortable (C A B : Set G) : Prop :=
  1 ≤ P.rank C true A ∧ 1 ≤ P.rank C false B ∧
    P.pooled C true B ≤ P.pooled C true A ∧
    ∃ E ⊆ A, E.ncard ≤ 1 ∧ P.pooled C false (A \ E) ≤ P.pooled C false B

lemma double_split (hk : 0 < k) (z : P.z ∈ C) (sep : Disjoint P.M C)
    {F H : Set G} (f : F ⊆ C) (h : H ⊆ C) (d : Disjoint F H)
    (nf : F.Nonempty) (nh : H.Nonempty) :
    ∃ A B, Disjoint A B ∧ A ∪ B = P.M ∪ (F ∪ H) ∧ A ∩ C = F ∧ B ∩ C = H ∧
      P.Comfortable C A B ∧ P.Rigid C A B := by
  obtain ⟨L,R,ds,eq,w,v,n⟩ := P.wings_split true P.sub (n := 2 * k + 2)
    (by omega) (by rw [P.size]; omega)
  have s : L ⊆ P.M := subset_union_left.trans eq.subset
  have t : R ⊆ P.M := subset_union_right.trans eq.subset
  have m := congrArg Set.ncard eq
  rw [ncard_union_eq ds,P.size] at m
  let A := L ∪ F
  let B := R ∪ H
  have dis : Disjoint A B := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨ds,sep.mono s h⟩,
      disjoint_union_right.mpr ⟨sep.symm.mono f t,d⟩⟩
  have wa : P.W true ⊆ A := w.trans subset_union_left
  have wb : P.W false ⊆ B := v.trans subset_union_left
  have ca : A ∩ C = F := by
    rw [show A = L ∪ F from rfl,union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.mp (sep.mono_left s),empty_union,inter_eq_self_of_subset_left f]
  have cb : B ∩ C = H := by
    rw [show B = R ∪ H from rfl,union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.mp (sep.mono_left t),empty_union,inter_eq_self_of_subset_left h]
  have al : A ∩ P.M = L := by
    rw [show A = L ∪ F from rfl,union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.mp (sep.symm.mono_left f),union_empty,
      inter_eq_self_of_subset_left s]
  have br : B ∩ P.M = R := by
    rw [show B = R ∪ H from rfl,union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.mp (sep.symm.mono_left h),union_empty,
      inter_eq_self_of_subset_left t]
  have a : P.localSize A = 2 * k + 2 := by rw [localSize,al,n]
  have b : P.localSize B = 2 * k + 1 := by rw [localSize,br]; omega
  have left := P.rank_three hk true wa (ca.symm ▸ nf : (A ∩ C).Nonempty) a.le
  have right := P.rank_three hk false wb (cb.symm ▸ nh : (B ∩ C).Nonempty) (by omega)
  refine ⟨A,B,dis,?_,ca,cb,⟨by omega,by omega,
    (P.rank_gain ((P.rank_cross hk true dis wa b.le).trans_eq left.symm)).le,?_⟩,
    P.double_rigid z sep left right (by omega) (by omega) (by omega)⟩
  · unfold A B
    rw [union_union_union_comm,eq]
  obtain ⟨x,hx⟩ := (ncard_pos (toFinite L)).mp (by omega)
  have sm : P.localSize (A \ {x}) ≤ 2 * k + 1 := by
    rw [localSize,sdiff_inter_right_comm,al,ncard_sdiff_singleton_of_mem hx,n]
    omega
  exact ⟨{x},singleton_subset_iff.mpr (.inl hx),by simp,
    (P.rank_gain ((P.rank_cross hk false (dis.symm.mono_right sdiff_subset) wb sm).trans_eq
      right.symm)).le⟩

omit [Finite G] in
lemma rank_empty (i : Bool) (s : Disjoint A C) : P.rank C i A = P.level i A := by
  simp [rank,view,disjoint_iff_inter_eq_empty.mp s]

lemma zero_split (hk : 0 < k) (z : P.z ∈ C) (sep : Disjoint P.M C) :
    ∃ A B, Disjoint A B ∧ A ∪ B = P.M ∧ A ∩ C = ∅ ∧ B ∩ C = ∅ ∧
      P.Comfortable C A B ∧ P.Rigid C A B := by
  obtain ⟨A,B,d,e,_,r,p⟩ := P.take_extra hk (E := ∅) (by simp) (by simp)
  rw [union_empty] at e
  have a := sep.mono_left (subset_union_left.trans e.subset)
  have b := sep.mono_left (subset_union_right.trans e.subset)
  have l := (P.rank_empty true a).trans r.left
  have t := (P.rank_empty false b).trans r.right
  refine ⟨A,B,d,e,disjoint_iff_inter_eq_empty.mp a,disjoint_iff_inter_eq_empty.mp b,
    ⟨by omega,by omega,?_,∅,empty_subset _,by simp,?_⟩,
    P.ordinary_rigid z sep l t r.high r.mid ?_⟩
  · apply le_of_lt; apply P.rank_gain
    rw [P.rank_empty true a,P.rank_empty true b]
    exact p.2.2.1
  · rw [sdiff_empty]
    apply le_of_lt; apply P.rank_gain
    rw [P.rank_empty false a,P.rank_empty false b]
    exact p.2.2.2
  rw [← ncard_union_eq d,e,P.size]

end FairMany.PairBlock
