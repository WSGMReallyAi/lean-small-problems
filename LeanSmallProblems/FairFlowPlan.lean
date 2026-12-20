module

public import LeanSmallProblems.FairFlowPO

/-! Simultaneous construction for any prescribed collection of group pools. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {X : I × Bool → Set G}
  {a b : I} {U : I → Set G}

variable [Finite G] (P : PairBlock G k) {A B S : Set G}

lemma mid_shape (hk : 0 < k) (i : Bool) (a : A ⊆ P.M) (d : Disjoint A B)
    (x : P.W (!i) ⊆ A) (y : P.W i ⊆ B) (m : A.ncard = 2 * k + 1) :
    P.level i A = 2 ∧ P.level (!i) A < 2 := by
  have s : A ⊆ P.T i := fun _ t ↦ ⟨a t,fun e ↦ disjoint_left.mp d t (y e)⟩
  have h := P.middle i (A := A) ⟨x,by rw [count,inter_eq_self_of_subset_left s,m]⟩
  have low (j) := P.below_token j (P.level_low hk j (A := A)
    ((P.local_le A).trans_eq m)) (fun t ↦ P.outside (a (t (mem_insert _ _))))
  refine ⟨by have := low i; omega,?_⟩
  by_contra! l
  have w := (P.reach_middle (!i) (low _) l).1.1
  rw [Bool.not_not] at w
  exact P.wing_absent d.symm y w

lemma private_plan (hk : 0 < k) (sub : S ⊆ P.M) (w : ∀ i, P.W i ⊆ S)
    (m : ℕ) (small : S.ncard ≤ 4 * k + 2)
    (thin : S.ncard ≤ 4 * k + 1 → S.ncard ≤ 4 * k ∧ S.ncard + 2 * m ≤ 2 * (5 * k + 4)) :
    ∃ A B, Disjoint A B ∧ A ∪ B = S ∧ P.Peace A B ∧ P.Guard m A B := by
  by_cases e : S.ncard = 4 * k + 2
  · obtain ⟨L,R,d,eq,x,y,n⟩ := P.wings_split false w (n := 2 * k + 1) (by omega) (by omega)
    have l : L ⊆ P.M := subset_union_left.trans (eq.subset.trans sub)
    have r : R ⊆ P.M := subset_union_right.trans (eq.subset.trans sub)
    have tot : L.ncard + R.ncard = 4 * k + 2 := by rw [← ncard_union_eq d,eq,e]
    obtain ⟨a,b⟩ := P.mid_shape hk true l d x y n
    obtain ⟨u,v⟩ := P.mid_shape hk false r d.symm y x (by omega)
    change P.level false L < 2 at b
    change P.level true R < 2 at v
    exact ⟨L,R,d,eq,by unfold Peace; omega,P.mid_guard m l r a u tot⟩
  obtain ⟨cap,c⟩ := thin (by omega)
  have big := ncard_le_ncard (union_subset (w true) (w false))
  rw [ncard_union_eq (show Disjoint (P.W true) (P.W false) from P.apart true),
    P.small,P.small] at big
  obtain ⟨L,R,d,eq,x,y,n⟩ := P.wings_split true w (n := S.ncard/2) (by omega) (by omega)
  have l : L ⊆ P.M := subset_union_left.trans (eq.subset.trans sub)
  have r : R ⊆ P.M := subset_union_right.trans (eq.subset.trans sub)
  have tot : L.ncard + R.ncard = S.ncard := by rw [← ncard_union_eq d,eq]
  have a := le_antisymm (P.tiny hk l (by omega)) (P.base true x)
  have b := le_antisymm (P.tiny hk r (by omega)) (P.base false y)
  have v := P.value_zero hk true (A := R) ((P.local_le _).trans (by omega))
    (P.wing_absent d x)
  have u := P.value_zero hk false (A := L) ((P.local_le _).trans (by omega))
    (P.wing_absent d.symm y)
  exact ⟨L,R,d,eq,by unfold Peace; omega,
    P.light_guard l r a b (by omega) (by omega) (by omega)⟩

lemma Network.plan {l : ℕ} (u : Network D a U) (d : Family D) (ok : ValidAt D a U l) (hk : 0 < k)
    (g : I) (thin : g ≠ a → (U g).ncard ≤ 4 * k + 1 →
      (U g).ncard ≤ 4 * k ∧ (U g).ncard + 2 * (U a).ncard ≤ 2 * (5 * k + 4)) :
    ∃ A B, Disjoint A B ∧ A ∪ B = U g ∧ (D g).Peace A B ∧
      (g = a → (D a).z ∈ A ∧ (D a).Source A B) ∧
      (g ≠ a → (D g).Guard (U a).ncard A B) := by
  by_cases e : g = a
  · subst g
    have eq : (D a).M \ ((D a).M \ U a) ∪ {(D a).z} = U a := by
      refine Subset.antisymm (union_subset ?_ (singleton_subset_iff.mpr u.token)) ?_
      · exact fun _ t ↦ by_contra fun h ↦ t.2 ⟨t.1,h⟩
      intro x t
      rcases ok.home t with h|h
      · exact .inr h
      exact .inl ⟨h,fun e ↦ e.2 t⟩
    have h := ncard_le_ncard (show (D a).M ∩ U a ⊆ U a \ {(D a).z} from
      fun _ t ↦ ⟨t.2,fun f ↦ (D a).outside ((mem_singleton_iff.mp f) ▸ t.1)⟩)
    rw [ncard_sdiff_singleton_of_mem u.token] at h
    have t := ncard_inter_add_ncard_sdiff_eq_ncard (D a).M (U a)
    rw [(D a).size] at t
    have := ok.small
    obtain ⟨A,B,dis,un,z,src,p⟩ := (D a).give hk (u.central a) (by omega)
    exact ⟨A,B,dis,un.trans eq,p,fun _ ↦ ⟨z,src⟩,fun n ↦ False.elim (n rfl)⟩
  by_cases h : (D g).M ⊆ U g
  · have no : (D g).z ∉ U g \ (D g).M :=
      fun t ↦ e (u.full.1 t.1 ((d.common a g) ▸ u.token))
    obtain ⟨A,B,dis,un,_,r,p⟩ := (D g).take_extra hk disjoint_sdiff_right no
    have eq := un.trans (union_sdiff_cancel h)
    refine ⟨A,B,dis,eq,p,fun q ↦ False.elim (e q),fun _ X Y f l v ↦ ?_⟩
    rcases (D g).regular_cost r f l v with ⟨z,c⟩|s
    · have := ok.bound g e
      rw [← eq,ncard_union_eq dis] at this
      exact .inl ⟨.inr z,by omega⟩
    exact .inr s
  have sub := (ok.pure g e).resolve_right h
  have small := ncard_lt_ncard (show U g ⊂ (D g).M from ⟨sub,h⟩)
  rw [(D g).size] at small
  obtain ⟨A,B,dis,eq,p,t⟩ := (D g).private_plan hk sub (u.wings g) (U a).ncard
    (by omega) (thin e)
  exact ⟨A,B,dis,eq,p,fun q ↦ False.elim (e q),fun _ ↦ t⟩

end FairMany.PairBlock
