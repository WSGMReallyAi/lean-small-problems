module

public import LeanSmallProblems.FairPoolLock

/-! A common integer weight makes the resource inequalities additive.
The coefficient on one unit is strictly between twice the possible saving
of a receiver and twice the replacement cost of the single-unit pair. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {C : Set G} {X : I × Bool → Set G}
variable [Finite G] (P : PairBlock G k) {A B U V : Set G}

noncomputable def bill (k : ℕ) (C A B : Set G) :=
  2 * (A.ncard + B.ncard) + (4 * k - 1) * used C A B

def Priced (C A B : Set G) : Prop :=
  ∀ ⦃U V⦄, Disjoint U V → P.pooled C true A ≤ P.pooled C true U →
    P.pooled C false B ≤ P.pooled C false V →
    bill k C A B ≤ bill k C U V ∧ (bill k C A B = bill k C U V →
      P.pooled C true U = P.pooled C true A ∧ P.pooled C false V = P.pooled C false B)

omit [Finite G] in
lemma pay_bill (h : P.SamePool C A B U V) (n : used C A B ≤ used C U V) :
    bill k C A B ≤ bill k C U V ∧ (bill k C A B = bill k C U V →
      P.pooled C true U = P.pooled C true A ∧ P.pooled C false V = P.pooled C false B) := by
  have := Nat.mul_le_mul_left (4 * k-1) n
  have := h.1
  unfold bill
  exact ⟨by omega,fun _ ↦ h.2 (by omega)⟩

lemma price_double (z : P.z ∈ C) (sep : Disjoint P.M C)
    (l : P.rank C true A = 3) (r : P.rank C false B = 3)
    (a : k + 1 < P.localSize A) (b : k + 1 < P.localSize B)
    (m : A.ncard = P.localSize A + 1) (n : B.ncard = P.localSize B + 1)
    (u : used C A B = 2) : P.Priced C A B := by
  intro U V d p q
  obtain ⟨x,y⟩ := P.locked z sep l r a b d p q
  obtain ⟨cx,tx,sx⟩ := P.triple_pay z sep p l x m
  obtain ⟨cy,ty,sy⟩ := P.triple_pay z sep q r y n
  apply P.pay_bill
  · exact ⟨by omega,fun _ ↦ ⟨sx (by omega),sy (by omega)⟩⟩
  rw [u,used]; omega

lemma unit_cost (z : P.z ∈ C) {i : Bool} (t : P.rank C i U = 3) :
    1 ≤ (U ∩ C).ncard :=
  (ncard_pos (toFinite _)).mpr ((P.view_token z).mp (P.level_three t (mem_insert _ _)))

lemma price_regular (hk : 0 < k) (z : P.z ∈ C) (sep : Disjoint P.M C)
    (r : P.Regular A B) (a : Disjoint A C) (b : Disjoint B C)
    (small : A.ncard + B.ncard ≤ 6 * k + 3) : P.Priced C A B := by
  intro U V d p q
  have zero : used C A B = 0 := by
    simp [used,disjoint_iff_inter_eq_empty.mp a,disjoint_iff_inter_eq_empty.mp b]
  by_cases pos : 0 < used C U V
  · have high := ((P.rank_empty true a).trans r.left).ge.trans (P.rank_le p)
    have mid := ((P.rank_empty false b).trans r.right).ge.trans (P.rank_le q)
    have big : 4 * k + 4 ≤ U.ncard + V.ncard := by
      by_cases t : 3 ≤ P.rank C false V
      · exact (P.high_three z sep true d high t).2.2
      have m := (P.reach_middle false (lt_of_not_ge t) mid).1
      have x := P.middle false (A := V) ⟨P.from_view (P.sub _) m.1,
        by rw [← P.view_count C]; exact m.2⟩
      rcases (P.high_cost d (P.high_raw high) (by omega)).2 x with ⟨_,c⟩|⟨_,_,l,v⟩
      · exact c
      have cost (W : Set G) : P.localSize W + (W ∩ C).ncard ≤ W.ncard := by
        unfold localSize
        rw [← ncard_union_eq (sep.mono inter_subset_right inter_subset_right)]
        exact ncard_le_ncard (union_subset inter_subset_left inter_subset_left)
      unfold used at pos
      have := cost U
      have := cost V
      omega
    have bound := Nat.mul_le_mul_left (4 * k-1) pos
    have lt : bill k C A B < bill k C U V := by unfold bill; rw [zero,mul_zero]; omega
    exact ⟨lt.le,fun eq ↦ False.elim (lt.ne eq)⟩
  obtain ⟨n,v⟩ := P.retain_regular z r a b d p q
  exact P.pay_bill (v (by omega)) n

omit [Finite G] in
lemma base_raw {i : Bool} (h : 1 ≤ P.rank C i U) : 1 ≤ P.level i U := by
  by_cases t : 4 ≤ P.rank C i U
  · exact le_trans (by decide : 1 ≤ 4) (P.high_raw t)
  rcases P.reach_base i (lt_of_not_ge t) h with w|m
  · exact P.base i (P.from_view (P.sub _) w)
  exact le_trans (by decide : 1 ≤ 2) (P.middle i ⟨P.from_view (P.sub _) m.1,
    by rw [← P.view_count C]; exact m.2⟩)

lemma price_single (hk : 0 < k) (z : P.z ∈ C) (sep : Disjoint P.M C)
    (l : P.rank C true A = 3) (r : P.rank C false B = 1)
    (m : A.ncard = P.localSize A + 1) (n : B.ncard = P.localSize B)
    (a : A.ncard = k + 2) (b : B.ncard = k + 1) (u : used C A B = 1) :
    P.Priced C A B := by
  intro U V d p q
  have x := l.ge.trans (P.rank_le p)
  have y := r.ge.trans (P.rank_le q)
  by_cases t : 4 ≤ P.rank C true U
  · have := (P.high_cost d (P.high_raw t) (P.base_raw y)).1
    have lt : bill k C A B < bill k C U V := by unfold bill; rw [u,mul_one]; omega
    exact ⟨lt.le,fun eq ↦ False.elim (lt.ne eq)⟩
  obtain ⟨cx,tx,sx⟩ := P.triple_pay z sep p l (by omega) m
  have ty := P.cheap_min false (P.base_raw y)
  apply P.pay_bill
  · refine ⟨by omega,fun e ↦ ⟨sx (by omega),?_⟩⟩
    have sm : P.localSize (P.view C V) ≤ 2 * k := by
      rw [localSize,P.view_private,← localSize]
      have := P.local_le V
      omega
    have lo : P.rank C false V < 4 := P.level_low hk false (by exact sm.trans (by omega))
    have no : ¬ insert P.z (P.W false) ⊆ P.view C V := by
      intro h
      have wing := P.from_view (P.sub _) (insert_subset_iff.mp h).2
      have h' := ncard_le_ncard (show P.W false ⊆ V ∩ P.M from
        subset_inter wing (P.sub _))
      rw [P.small,← localSize] at h'
      obtain ⟨v,hv,c⟩ := (P.view_token z).mp (h (mem_insert _ _))
      have : P.localSize V < V.ncard := ncard_lt_ncard
        ⟨inter_subset_left,fun t ↦ disjoint_left.mp sep (t hv).2 c⟩
      omega
    have mid := P.below_token false lo no
    have eq : P.rank C false V = 1 := by
      by_contra t
      have := (P.reach_middle false mid (by change 2 ≤ P.rank C false V; omega)).1.2
      have := P.count_le_local false (P.view C V)
      omega
    have := (P.local_tie q (r.trans eq.symm)).1
    have := P.local_le V
    unfold pooled
    rw [r,eq,show P.localSize V = P.localSize B by omega,show V.ncard = B.ncard by omega]
  rw [u,used]; omega

theorem price_efficient [Finite I] (p : Partitioned X)
    (h : ∀ i, (D i).Priced C (X (i, true)) (X (i, false))) :
    Efficient (exchangeable D C) X := by
  classical
  let := Fintype.ofFinite I
  intro Y f w
  have t (i) := h i (pair_dis f i) (w (i,true)) (w (i,false))
  let cost (Z : I × Bool → Set G) (i : I) := bill k C (Z (i,true)) (Z (i,false))
  have form (Z : I × Bool → Set G) :
      ∑ i, cost Z i = 2 * ∑ i, mass Z i + (4 * k - 1) * ∑ i, used C (Z (i,true)) (Z (i,false)) := by
    unfold cost bill
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    rfl
  have eq : ∑ i, cost X i = ∑ i, cost Y i := by
    apply le_antisymm (Finset.sum_le_sum (fun i _ ↦ (t i).1))
    rw [form,form]
    have full : (⋃ i, X i) = univ := eq_univ_of_forall fun x ↦ mem_iUnion.mpr (p.2 x)
    have sub : Feasible (fun j ↦ Y j ∩ C) := fun _ _ _ a b ↦ f a.1 b.1
    apply Nat.add_le_add <;> apply Nat.mul_le_mul_left
    · rw [total p.1,total f,full]; exact ncard_le_ncard (subset_univ _)
    exact (total sub).le.trans ((ncard_le_ncard
      (iUnion_subset fun _ ↦ inter_subset_right)).trans_eq (Supply.total_common p C).symm)
  rintro ⟨g,i⟩
  have same := (t g).2 ((Finset.sum_eq_sum_iff_of_le
    (fun j _ ↦ (t j).1)).mp eq g (Finset.mem_univ _))
  cases i
  · exact same.2.le
  exact same.1.le

end FairMany.PairBlock
