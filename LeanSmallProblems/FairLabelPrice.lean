module

public import LeanSmallProblems.FairLabelBound

/-! Charge only the labels used by a source. Unpriced labels are
ordinary filler for all pairs that receive extra stock. -/
@[expose] public section
namespace FairMany.PairBlock
open Set

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {X : I × Bool → Set G}
  {T A B U V S : Set G} [Finite G] (P : PairBlock G k)

def LabelShape (T S : Set G) :=
  (P.z ∈ T ∧ S = P.SingleStock P.z) ∨
  (P.M ⊆ S ∧ Disjoint S T ∧ S.ncard ≤ 6 * k + 3 ∧ (P.z ∉ T → S = P.M))

def LabelPay (T A B : Set G) : Prop :=
  ∀ ⦃U V⦄, Disjoint U V → P.score true A ≤ P.score true U →
    P.score false B ≤ P.score false V →
    bill k T A B ≤ bill k T U V ∧ (bill k T A B = bill k T U V → P.Same A B U V)

lemma label_split (hk : 0 < k) (sep : Disjoint P.M T) (plan : P.LabelShape T S) :
    ∃ A B, Disjoint A B ∧ A ∪ B = S ∧ P.Peace A B ∧ P.LabelPay T A B := by
  have price {U V : Set G} (x : P.z ∈ T) (h : P.z ∈ U ∨ P.z ∈ V) :
      4*k-1 ≤ (4*k-1) * used T U V := by
    have t : 1 ≤ used T U V := by
      unfold used
      rcases h with t|t
      · have := (ncard_pos (toFinite (U ∩ T))).mpr ⟨_,t,x⟩
        omega
      have := (ncard_pos (toFinite (V ∩ T))).mpr ⟨_,t,x⟩
      omega
    simpa using Nat.mul_le_mul_left (4*k-1) t
  rcases plan with ⟨z,rfl⟩|⟨m,d,small,fix⟩
  · obtain ⟨A,B,dis,u,_,src,p⟩ := P.give hk (Subset.refl P.center)
      (by rw [P.center_size]; omega)
    have size : A.ncard + B.ncard = 2*k+3 := by
      have c := ncard_sdiff_add_ncard_of_subset (show P.center ⊆ P.M from sdiff_subset)
      rw [P.size,P.center_size] at c
      rw [← ncard_union_eq dis,u,union_singleton,ncard_insert_of_notMem
        (fun h : P.z ∈ P.M \ P.center ↦ P.outside h.1)]; omega
    have token : used T A B = 1 := by
      unfold used
      rw [← ncard_union_eq (dis.mono inter_subset_left inter_subset_left),
        ← union_inter_distrib_right,u,union_inter_distrib_right,
        disjoint_iff_inter_eq_empty.mp (sep.mono_left sdiff_subset),empty_union,
        inter_eq_self_of_subset_left (singleton_subset_iff.mpr z),ncard_singleton]
    refine ⟨A,B,dis,u,p,?_⟩
    intro U V dd l r
    obtain ⟨c,t⟩ := P.source_cost src dd l r
    unfold bill
    rw [token,mul_one]
    by_cases h : P.z ∈ U
    · have := price (V := V) z (.inl h)
      exact ⟨by omega,fun e ↦ (t (by omega)).2⟩
    have := P.source_no_token src dd l r h
    exact ⟨by omega,fun e ↦ by omega⟩
  have no : P.z ∉ S \ P.M := by
    intro h
    by_cases t : P.z ∈ T
    · exact disjoint_left.mp d h.1 t
    exact P.outside ((fix t).subset h.1)
  obtain ⟨A,B,dis,u,_,reg,p⟩ := P.take_extra hk disjoint_sdiff_right no
  rw [union_sdiff_cancel m] at u
  have count : A.ncard + B.ncard = S.ncard := by rw [← ncard_union_eq dis,u]
  have none : used T A B = 0 := by
    unfold used
    rw [← ncard_union_eq (dis.mono inter_subset_left inter_subset_left),
      ← union_inter_distrib_right,u,disjoint_iff_inter_eq_empty.mp d,ncard_empty]
  refine ⟨A,B,dis,u,p,?_⟩
  intro U V dd l r
  unfold bill
  rw [none,mul_zero]
  rcases P.regular_cost reg dd l r with ⟨q,c⟩|⟨v,e⟩
  · have lt : 2*(A.ncard+B.ncard) < 2*(U.ncard+V.ncard) + (4*k-1)*used T U V := by
      by_cases h : P.z ∈ T
      · have := price (U := U) h (.inr q)
        omega
      rw [fix h,P.size] at count
      omega
    exact ⟨by omega,fun e ↦ by omega⟩
  exact ⟨by omega,fun t ↦ e (by omega)⟩

theorem label_efficient [Finite I] (p : Partitioned X)
    (h : ∀ i, (D i).LabelPay T (X (i, true)) (X (i, false))) :
    Efficient (market D) X := by
  classical
  let := Fintype.ofFinite I
  intro Y f w
  have t (i) := h i (pair_dis f i) (w (i,true)) (w (i,false))
  let cost (Z : I × Bool → Set G) (i : I) := bill k T (Z (i,true)) (Z (i,false))
  have form (Z : I × Bool → Set G) :
      ∑ i, cost Z i = 2 * ∑ i, mass Z i + (4 * k - 1) * ∑ i, used T (Z (i,true)) (Z (i,false)) := by
    unfold cost bill
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    rfl
  have eq : ∑ i, cost X i = ∑ i, cost Y i := by
    apply le_antisymm (Finset.sum_le_sum (fun i _ ↦ (t i).1))
    rw [form,form]
    have full : (⋃ i, X i) = univ := eq_univ_of_forall fun x ↦ mem_iUnion.mpr (p.2 x)
    have sub : Feasible (fun j ↦ Y j ∩ T) := fun _ _ _ a b ↦ f a.1 b.1
    apply Nat.add_le_add <;> apply Nat.mul_le_mul_left
    · rw [total p.1,total f,full]; exact ncard_le_ncard (subset_univ _)
    exact (total sub).le.trans ((ncard_le_ncard
      (iUnion_subset fun _ ↦ inter_subset_right)).trans_eq (Supply.total_common p T).symm)
  rintro ⟨g,i⟩
  have same := (t g).2 ((Finset.sum_eq_sum_iff_of_le
    (fun j _ ↦ (t j).1)).mp eq g (Finset.mem_univ _))
  cases i
  · exact same.2.le
  exact same.1.le

end FairMany.PairBlock
