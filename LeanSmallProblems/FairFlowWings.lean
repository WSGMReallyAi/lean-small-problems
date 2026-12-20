module

public import LeanSmallProblems.FairFlowExchange

/-! Local geometry of a pair that gives away at least two private goods. -/
@[expose] public section
namespace FairMany.PairBlock
open Set

variable {G : Type*} [Finite G] {k : ℕ} (P : PairBlock G k)
  {A B S : Set G} {i : Bool}

lemma wings_split (i : Bool) (w : ∀ j, P.W j ⊆ S) {n : ℕ}
    (lo : k + 1 ≤ n) (hi : n + (k + 1) ≤ S.ncard) :
    ∃ L R, Disjoint L R ∧ L ∪ R = S ∧ P.W i ⊆ L ∧ P.W (!i) ⊆ R ∧ L.ncard = n := by
  have h : P.W i ⊆ S \ P.W (!i) :=
    fun _ t ↦ ⟨w _ t,disjoint_left.mp (P.apart i) t⟩
  have := ncard_sdiff_add_ncard_of_subset (w (!i))
  rw [P.small] at this
  obtain ⟨L,l,s,m⟩ := exists_subsuperset_card_eq (n := n) h
    (by rwa [P.small]) (by omega)
  exact ⟨L,S \ L,disjoint_sdiff_right,union_sdiff_cancel (s.trans sdiff_subset),
    l,fun _ t ↦ ⟨w _ t,fun e ↦ (s e).2 t⟩,m⟩

omit [Finite G] in
lemma envy_size (a : A ⊆ P.M) (b : B ⊆ P.M)
    (h : P.score i B ≤ P.score i A) (lt : A.ncard < B.ncard) : 1 ≤ P.level i A := by
  by_contra! small
  have e := P.level_le h
  have t := (P.sizes h (by omega)).1
  rw [localSize,localSize,inter_eq_self_of_subset_left a,inter_eq_self_of_subset_left b] at t
  omega

omit [Finite G] in
lemma own_wing (h : P.level i A = 1) : P.W i ⊆ A :=
  (P.reach_base i (by omega : P.level i A < 4) h.ge).resolve_right
    fun m ↦ (P.middle i m).not_gt (by omega)

lemma tiny (hk : 0 < k) (a : A ⊆ P.M) (s : A.ncard ≤ 2 * k) :
    P.level i A ≤ 1 := by
  have l := P.local_le A
  have t := P.below_token i (P.level_low hk i (A := A) (by omega))
    (fun h ↦ P.outside (a (h (mem_insert _ _))))
  by_contra! m
  have := (P.reach_middle i t m).1.2
  have := P.count_le_local i A
  omega

lemma depleted (hk : 0 < k) (a : A ⊆ P.M) (b : B ⊆ P.M)
    (d : Disjoint A B) (small : A.ncard + B.ncard ≤ 4 * k + 1)
    (fair : P.score (!i) A ≤ P.score (!i) B) :
    P.level i A ≤ 1 := by
  by_cases s : A.ncard ≤ 2 * k
  · exact P.tiny hk a s
  have e := P.envy_size b a fair (by omega)
  have w := P.own_wing (le_antisymm (P.tiny hk b (by omega)) e)
  have r := P.fair_low i d ⟨∅,empty_subset _,by simp,by simpa using fair⟩
  have n := P.other (!i) w d.symm
  rw [Bool.not_not] at n
  have t := P.below_token i (P.below_high i r (by omega))
    (fun h ↦ P.outside (a (h (mem_insert _ _))))
  by_contra! m
  exact P.wing_absent d.symm w (P.reach_middle i t m).1.1

lemma wing_min (hk : 0 < k) (a : A ⊆ P.M) (b : B ⊆ P.M)
    (fair : P.score i B ≤ P.score i A) (big : 2 * k + 2 ≤ A.ncard + B.ncard) :
    k + 1 ≤ A.ncard := by
  by_contra! s
  have w := P.own_wing (le_antisymm (P.tiny hk a (i := i) (by omega))
    (P.envy_size a b fair (by omega)))
  have := ncard_le_ncard w
  rw [P.small] at this
  omega

omit [Finite G] in
lemma wing_pay (a : A ⊆ P.M) (b : B ⊆ P.M) (e : A.ncard = B.ncard)
    (l : P.level i A ≤ 1) (w : P.W i ⊆ B) : P.score i A ≤ P.score i B := by
  rcases (l.trans (P.base i w)).eq_or_lt with h|h
  · exact (P.same_score h (by rw [localSize,localSize,inter_eq_self_of_subset_left a,
      inter_eq_self_of_subset_left b,e]) e).ge
  exact (P.gain i h).le

lemma force_wings (hk : 0 < k) (sub : S ⊆ P.M) (w : ∀ i, P.W i ⊆ S)
    (d : Disjoint A B) (eq : A ∪ B = S) (small : S.ncard ≤ 4 * k + 1)
    (f : P.score true B ≤ P.score true A) (g : P.score false A ≤ P.score false B)
    (stop : ¬ P.Improves true A B S) :
    P.level true A = 1 ∧ P.level false B = 1 := by
  have a : A ⊆ P.M := subset_union_left.trans (eq.subset.trans sub)
  have b : B ⊆ P.M := subset_union_right.trans (eq.subset.trans sub)
  have c : A.ncard + B.ncard = S.ncard := by rw [← ncard_union_eq d,eq]
  have big : 2 * k + 2 ≤ S.ncard := by
    have h := ncard_le_ncard (union_subset (w true) (w false))
    rw [ncard_union_eq (show Disjoint (P.W true) (P.W false) from P.apart true),
      P.small,P.small] at h
    omega
  have t := P.depleted hk a b d (by omega) (i := true) g
  have u := P.depleted hk b a d.symm (by omega) (i := false) f
  obtain ⟨L,R,dis,un,x,y,m⟩ := P.wings_split true w
    (P.wing_min hk a b f (by omega)) (by have := P.wing_min hk b a g (by omega); omega)
  have n : R.ncard = B.ncard := by rw [← un,ncard_union_eq dis] at c; omega
  have l : L ⊆ S := subset_union_left.trans un.subset
  have r : R ⊆ S := subset_union_right.trans un.subset
  by_contra bad
  refine stop ⟨L,R,l,r,dis,P.wing_pay a (l.trans sub) m.symm t x,
    P.wing_pay b (r.trans sub) n.symm u y,?_⟩
  by_cases e : P.level true A = 1
  · exact .inr (P.gain false (lt_of_lt_of_le (by omega) (P.base false y)))
  exact .inl (P.gain true (lt_of_lt_of_le (by omega) (P.base true x)))

end FairMany.PairBlock
