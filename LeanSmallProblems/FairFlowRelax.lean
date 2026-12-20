module

public import LeanSmallProblems.FairFlowTrim

/-! Combining the exact and relaxed splits with a common efficiency proof. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {X : I × Bool → Set G}
  {a b : I} {U : I → Set G}
variable [Finite G] {l : ℕ} (P : PairBlock G k) {A B S : Set G}

lemma edge_plan (hk : 0 < k) (pos : 0 < l) (m : ℕ) (sub : S ⊆ P.M)
    (w : ∀ i, P.W i ⊆ S) (edge : S.ncard = 4 * k + 1) (room : S.ncard + 2 * m ≤ 2 * (5 * k + 4)) :
    ∃ A B, Disjoint A B ∧ A ∪ B = S ∧ P.Calm l S A B ∧ P.Guard m A B := by
  obtain ⟨A,B,d,eq,x,y,n⟩ := P.wings_split true w (n := 2 * k + 1) (by omega) (by omega)
  have a : A ⊆ P.M := subset_union_left.trans (eq.subset.trans sub)
  have b : B ⊆ P.M := subset_union_right.trans (eq.subset.trans sub)
  have tot : A.ncard + B.ncard = S.ncard := by rw [← ncard_union_eq d,eq]
  have hi := P.base true x
  have hr := P.base false y
  have low := P.below_token true (P.level_low hk true ((P.local_le A).trans_eq n))
    (fun h ↦ P.outside (a (h (mem_insert _ _))))
  have left : P.level true A = 1 := by
    by_contra ne
    exact P.wing_absent d.symm y (P.reach_middle true low (by omega)).1.1
  have right := le_antisymm (P.tiny hk b (by omega)) hr
  have cross := P.value_zero hk true (A := B) ((P.local_le B).trans (by omega))
    (P.wing_absent d x)
  refine ⟨A,B,d,eq,⟨.inl hi,.inl hr,P.no_trim (P.gain true (cross.trans_le hi)).le,?_⟩,
    P.light_guard a b left right (by omega) (by omega) (by omega)⟩
  obtain ⟨t,ht⟩ := (ncard_pos (toFinite A)).mp (by omega)
  have c := ncard_sdiff_singleton_of_mem ht
  have z := P.value_zero hk false (A := A \ {t}) ((P.local_le _).trans (by omega))
    (fun h ↦ P.wing_absent d.symm y (h.trans sdiff_subset))
  exact ⟨{t},singleton_subset_iff.mpr ht,by rw [ncard_singleton]; omega,
    (P.gain false (z.trans_le hr)).le⟩

lemma Network.flex (u : Network D a U) (d : Family D) (ok : ValidAt D a U l) (hk : 0 < k)
    (hl : l ≤ k) (g : I) :
    ∃ A B, Disjoint A B ∧ A ∪ B = U g ∧ (D g).Calm l (U g) A B ∧
      (g = a → (D a).z ∈ A ∧ (D a).Source A B) ∧
      (g ≠ a → (D g).Guard (U a).ncard A B) := by
  by_cases std : g ≠ a → (U g).ncard ≤ 4 * k + 1 →
      (U g).ncard ≤ 4 * k ∧ (U g).ncard + 2 * (U a).ncard ≤ 2 * (5 * k + 4)
  · obtain ⟨A,B,f,t,p,r,s⟩ := u.plan d ok hk g std
    exact ⟨A,B,f,t,p.calm,r,s⟩
  push Not at std
  obtain ⟨ne,small,fail⟩ := std
  have sub := (ok.pure g ne).resolve_right fun t ↦ by
    have := ncard_le_ncard t
    rw [(D g).size] at this
    omega
  suffices ∃ A B, Disjoint A B ∧ A ∪ B = U g ∧ (D g).Calm l (U g) A B ∧
      (D g).Guard (U a).ncard A B by
    obtain ⟨A,B,f,t,p,r⟩ := this
    exact ⟨A,B,f,t,p,fun e ↦ False.elim (ne e),fun _ ↦ r⟩
  rcases ok.thin g ne small with h|⟨h,v⟩
  · exact (D g).high_plan hk hl _ sub (u.wings g) small h
  exact (D g).edge_plan hk (by omega) _ sub (u.wings g) (by omega) v

lemma Protected.outside_le {P : PairBlock G k} {i : Bool} (h : P.Protected i S A)
    (hk : 0 < k) (sub : P.M \ S ⊆ P.center) (away : B ∩ P.M ⊆ P.M \ S) :
    P.score i B ≤ P.score i A := by
  have low := P.center_low hk i (away.trans sub)
  rcases h with pos|size
  · exact (P.gain i (low.trans_le pos)).le
  rcases (show P.level i B ≤ P.level i A by omega).eq_or_lt with e|e
  · exact Prod.Lex.toLex_le_toLex.mpr (.inr ⟨e,Prod.Lex.toLex_le_toLex.mpr
      (.inl ((ncard_le_ncard away).trans_lt size))⟩)
  exact (P.gain i e).le

end FairMany.PairBlock
