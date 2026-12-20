module

public import LeanSmallProblems.FairPoolGap

/-! Two successive conservation laws: occupied common slots first,
total bundle sizes second. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {C : Set G} {X : I × Bool → Set G}
variable [Finite G] (P : PairBlock G k) {A B U V : Set G}

def SamePool (C A B U V : Set G) : Prop :=
  A.ncard + B.ncard ≤ U.ncard + V.ncard ∧ (A.ncard + B.ncard = U.ncard + V.ncard →
    P.pooled C true U = P.pooled C true A ∧ P.pooled C false V = P.pooled C false B)

noncomputable def used (C A B : Set G) := (A ∩ C).ncard + (B ∩ C).ncard

def Retains (C A B : Set G) : Prop :=
  ∀ ⦃U V⦄, Disjoint U V → P.pooled C true A ≤ P.pooled C true U →
    P.pooled C false B ≤ P.pooled C false V →
    used C A B ≤ used C U V ∧ (used C A B = used C U V → P.SamePool C A B U V)

lemma triple_pay (z : P.z ∈ C) (sep : Disjoint P.M C) {i : Bool}
    (p : P.pooled C i A ≤ P.pooled C i U) (l : P.rank C i A = 3)
    (r : P.rank C i U = 3) (size : A.ncard = P.localSize A + 1) :
    1 ≤ (U ∩ C).ncard ∧ A.ncard ≤ U.ncard ∧
      (A.ncard = U.ncard → P.pooled C i U = P.pooled C i A) := by
  have h := (P.view_token z).mp ((P.level_three r) (mem_insert _ _))
  have pos := (ncard_pos (toFinite _)).mpr h
  obtain ⟨x,t,m⟩ := h
  have c : P.localSize U < U.ncard := ncard_lt_ncard
    ⟨inter_subset_left,fun e ↦ disjoint_left.mp sep (e t).2 m⟩
  have e := l.trans r.symm
  have := (P.local_tie p e).1
  refine ⟨pos,by omega,fun eq ↦ ?_⟩
  unfold pooled
  rw [e,eq,show P.localSize A = P.localSize U by omega]

lemma retain_double (z : P.z ∈ C) (sep : Disjoint P.M C)
    (l : P.rank C true A = 3) (r : P.rank C false B = 3)
    (a : k + 1 < P.localSize A) (b : k + 1 < P.localSize B)
    (m : A.ncard = P.localSize A + 1) (n : B.ncard = P.localSize B + 1)
    (u : used C A B = 2) : P.Retains C A B := by
  intro U V d p q
  obtain ⟨x,y⟩ := P.locked z sep l r a b d p q
  obtain ⟨cx,tx,sx⟩ := P.triple_pay z sep p l x m
  obtain ⟨cy,ty,sy⟩ := P.triple_pay z sep q r y n
  unfold used at *
  exact ⟨by omega,fun _ ↦ ⟨by omega,fun _ ↦ ⟨sx (by omega),sy (by omega)⟩⟩⟩

omit [Finite G] in
lemma pooled_empty (i : Bool) (d : Disjoint A C) : P.pooled C i A = P.score i A := by
  unfold pooled
  rw [P.rank_empty i d]; rfl

lemma retain_regular (z : P.z ∈ C) (r : P.Regular A B)
    (a : Disjoint A C) (b : Disjoint B C) : P.Retains C A B := by
  intro U V d p q
  have zero : used C A B = 0 := by
    simp [used,disjoint_iff_inter_eq_empty.mp a,disjoint_iff_inter_eq_empty.mp b]
  refine ⟨zero.le.trans (Nat.zero_le _),fun e ↦ ?_⟩
  unfold used at e zero
  have u : Disjoint U C := disjoint_iff_inter_eq_empty.mpr
    ((ncard_eq_zero (toFinite _)).mp (by omega))
  have v : Disjoint V C := disjoint_iff_inter_eq_empty.mpr
    ((ncard_eq_zero (toFinite _)).mp (by omega))
  rw [P.pooled_empty _ a,P.pooled_empty _ u] at p
  rw [P.pooled_empty _ b,P.pooled_empty _ v] at q
  unfold SamePool
  rw [P.pooled_empty _ a,P.pooled_empty _ u,P.pooled_empty _ b,P.pooled_empty _ v]
  exact (P.regular_cost r d p q).resolve_left fun h ↦ disjoint_left.mp v h.1 z

theorem retains_efficient [Finite I] (p : Partitioned X)
    (h : ∀ i, (D i).Retains C (X (i, true)) (X (i, false))) :
    Efficient (exchangeable D C) X := by
  classical
  let := Fintype.ofFinite I
  intro Y f w
  have t (i) := h i (pair_dis f i) (w (i, true)) (w (i, false))
  let count (Z : I × Bool → Set G) (i : I) := used C (Z (i, true)) (Z (i, false))
  have eq : ∑ i, count X i = ∑ i, count Y i := by
    apply le_antisymm (Finset.sum_le_sum (fun i _ ↦ (t i).1))
    have sub : Feasible (fun j ↦ Y j ∩ C) := fun _ _ _ a b ↦ f a.1 b.1
    exact (total sub).le.trans ((ncard_le_ncard
      (iUnion_subset fun _ ↦ inter_subset_right)).trans_eq (Supply.total_common p C).symm)
  have localPay (i) := (t i).2 ((Finset.sum_eq_sum_iff_of_le
    (fun j _ ↦ (t j).1)).mp eq i (Finset.mem_univ _))
  have full : (⋃ i, X i) = univ := eq_univ_of_forall fun x ↦ mem_iUnion.mpr (p.2 x)
  have size : ∑ i, mass X i = ∑ i, mass Y i := by
    refine le_antisymm (Finset.sum_le_sum fun i _ ↦ (localPay i).1) ?_
    rw [total p.1,total f,full]
    exact ncard_le_ncard (subset_univ _)
  rintro ⟨g,i⟩
  have same := (localPay g).2 ((Finset.sum_eq_sum_iff_of_le
    (fun j _ ↦ (localPay j).1)).mp size g (Finset.mem_univ _))
  cases i
  · exact same.2.le
  exact same.1.le

end FairMany.PairBlock
