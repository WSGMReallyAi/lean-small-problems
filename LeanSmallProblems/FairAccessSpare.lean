module

public import LeanSmallProblems.FairAccessPair

/-! An agent with no acceptable token permits their partner to hold
all extra goods. The pair cannot reduce its total size. -/
@[expose] public section
namespace FairMany.PairBlock
open Set

variable {G : Type*} {k : ℕ} {C F H A B U V : Set G} (P : PairBlock G k) [Finite G]

def Firm (F H A B : Set G) :=
  ∀ ⦃U V⦄, Disjoint U V → P.listed F true A ≤ P.listed F true U →
    P.listed H false B ≤ P.listed H false V →
    A.ncard + B.ncard ≤ U.ncard + V.ncard ∧ (A.ncard + B.ncard = U.ncard + V.ncard →
      P.listed F true U ≤ P.listed F true A ∧ P.listed H false V ≤ P.listed H false B)

omit [Finite G] in
lemma tier_le {i : Bool} (h : P.listed F i A ≤ P.listed F i B) :
    P.tier F i A ≤ P.tier F i B :=
  le_of_not_gt fun t ↦ (Prod.Lex.toLex_lt_toLex.mpr (.inl t) :
    P.listed F i B < P.listed F i A).not_ge h

lemma project (i : Bool) (h : ¬ (A ∩ F).Nonempty ∨ 4 ≤ P.tier F i A) :
    P.tier F i A = P.level i (A ∩ P.M) := by
  have le : P.level i (A ∩ P.M) ≤ P.tier F i A :=
    P.level_mono i ((inter_subset_left.trans (P.mask_eq F A).symm.subset).trans
      inter_subset_left) (fun m ↦ False.elim (P.outside m.2))
  refine le_antisymm ?_ le
  rcases h with no|big
  · exact P.level_mono i (P.mask_eq F A).subset
      (fun m ↦ False.elim (no (P.mask_z.mp m)))
  by_cases top : 5 ≤ P.tier F i A
  · have t := P.level_five top
    have u : P.T (!i) ⊆ A ∩ P.M :=
      (subset_inter t sdiff_subset).trans (P.mask_eq F A).subset
    exact (P.top i t).le.trans (P.top i u).ge
  have e : P.tier F i A = 4 := by omega
  exact e.le.trans (P.high i ((P.level_four e).trans
    (P.count_mono i (P.mask_eq F A).subset)))

lemma firm_empty (l : P.tier F true A = 4) (r : P.tier ∅ false B = 2)
    (a : P.localSize A = 2 * k + 2) (b : P.localSize B = 2 * k + 1) : P.Firm F ∅ A B := by
  intro U V d p q
  have h := l.ge.trans (P.tier_le p)
  have t := r.ge.trans (P.tier_le q)
  have hi := P.project (F := F) true (.inr h)
  have mid := P.project (F := ∅) (A := V) false (.inl (by simp))
  have top := h.trans_eq hi
  have low := t.trans_eq mid
  have dis := d.mono (inter_subset_left (t := P.M)) (inter_subset_left (t := P.M))
  obtain ⟨x,y,c,v⟩ := ((P.high_cost dis top (by omega)).2 low).resolve_left
    (fun u ↦ P.outside u.1.2)
  simp only [localSize,inter_assoc,inter_self] at c v
  have ties (i : Bool) (E W Z : Set G) (pay : P.listed E i W ≤ P.listed E i Z)
      (e : P.tier E i W = P.tier E i Z) (f : P.localSize W = P.localSize Z) :
      W.ncard ≤ Z.ncard ∧ (W.ncard = Z.ncard → P.listed E i Z ≤ P.listed E i W) := by
    unfold listed at *
    rw [e,f] at pay ⊢
    simp only [Prod.Lex.toLex_le_toLex,lt_self_iff_false,false_or,true_and] at pay
    exact ⟨pay,fun eq ↦ by rw [eq]⟩
  have left := ties true F A U p (l.trans (hi.trans x).symm) (a.trans c.symm)
  have right := ties false ∅ B V q (r.trans (mid.trans y).symm) (b.trans v.symm)
  exact ⟨Nat.add_le_add left.1 right.1,fun e ↦ ⟨left.2 (by omega),right.2 (by omega)⟩⟩

lemma no_token (i : Bool) (m : A ⊆ P.M) (d : Disjoint P.M F) :
    P.tier F i A = P.level i A := by
  rw [P.project i (.inl (by rw [disjoint_iff_inter_eq_empty.mp (d.mono_left m)]; simp)),
    inter_eq_self_of_subset_left m]

def Ready (F H A B : Set G) :=
  1 ≤ P.tier F true A ∧ 1 ≤ P.tier H false B ∧
    P.tier F true B < P.tier F true A ∧ P.tier H false A < P.tier H false B ∧
    P.Firm F H A B

lemma spare_split (hk : 0 < k) (sep : Disjoint P.M C) (f : F ⊆ C) :
    ∃ A B, Disjoint A B ∧ A ∪ B = P.M ∪ C ∧ P.Ready F ∅ A B := by
  obtain ⟨L,R,d,u,_,reg,w⟩ := P.take_extra hk (E := ∅) (by simp) (by simp)
  rw [union_empty] at u
  have l : L ⊆ P.M := subset_union_left.trans u.subset
  have r : R ⊆ P.M := subset_union_right.trans u.subset
  have priv : (L ∪ C) ∩ P.M = L := by
    rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp sep.symm,union_empty,
      inter_eq_self_of_subset_left l]
  have high : P.tier F true (L ∪ C) = 4 := by
    have t := P.tier_mono (F := F) (H := F) true (A := L) (B := L ∪ C)
      (inter_subset_left.trans subset_union_left)
      (fun h ↦ h.mono (inter_subset_inter subset_union_left Subset.rfl))
    rw [P.no_token true l (sep.mono_right f),reg.left] at t
    rw [P.project true (.inr t),priv,reg.left]
  have mid := (P.no_token (F := ∅) false r (by simp)).trans reg.right
  refine ⟨L ∪ C,R,disjoint_union_left.mpr ⟨d,sep.symm.mono_right r⟩,
    by rw [union_right_comm,u],by omega,by omega,?_,?_,P.firm_empty high mid ?_ reg.mid⟩
  · rw [P.no_token true r (sep.mono_right f),high,← reg.left]
    exact w.2.2.1
  · rw [P.project false (.inl (by simp)),priv,mid,← reg.right]
    exact w.2.2.2
  rw [localSize,priv]
  simpa [localSize,inter_eq_self_of_subset_left l] using reg.high

end FairMany.PairBlock
