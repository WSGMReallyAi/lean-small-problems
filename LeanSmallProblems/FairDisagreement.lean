module

public import LeanSmallProblems.FairReturn

/-! Pairwise tests for uniform EF1 and global Pareto optimality.
The common score comparison can be made on any order-preserving
normalizations of the individual preferences. -/
@[expose] public section
namespace FairMany
open Set Function Growing

variable {I G R L : Type*} [LinearOrder R] [LinearOrder L] [Finite I] [Finite G] [Nonempty I]
  {u : I → Set G → R} {k : ℕ}

/-- A full bilateral transfer. The two packages A and C are disjoint,
and D is the set of goods retained by the owner. -/
structure SplitGap (v w : Set G → R) (k : ℕ) (A C D : Set G) : Prop where
  first : A.Nonempty
  second : C.Nonempty
  size : D.ncard = k
  ac : Disjoint A C
  ad : Disjoint A D
  cd : Disjoint C D
  gain : w C < w A
  proper : ∀ P, P ⊂ A ∪ D → v P ≤ w C
  trade : v (C ∪ D) ≤ w C

omit [Finite I] [Nonempty I] in
lemma SplitGap.both {v w : Set G → R} {A C D : Set G}
    (h : SplitGap v w k A C D) (hv : StrictMono v) (hk : 0 < k) :
    v A < w A ∧ v C < w C := by
  obtain ⟨x,p⟩ := (ncard_pos (s := D) (by toFinite_tac)).mp (h.size.symm ▸ hk)
  exact ⟨(h.proper A ⟨subset_union_left,fun e ↦
      disjoint_left.mp h.ad (e (.inr p)) p⟩).trans_lt h.gain,
    (hv (show C ⊂ C ∪ D from ⟨subset_union_left,fun e ↦
      disjoint_left.mp h.cd (e (.inr p)) p⟩)).trans_le h.trade⟩

/-- The minimum floor is taken only over raisable agents. Trading
with a residual claimant keeps the next agent inside that set. -/
theorem uniform_gaps (hu : ∀ l, StrictMono (u l)) (hk : 0 < k)
    (v : I → Set G → L) (ord : ∀ l A B, u l A ≤ u l B ↔ v l A ≤ v l B)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ Paid u k Y ∧ ∃ i, Fails u Y k (Y i) ∧
      ∀ q A, Claim u Y k i q A → SplitGap (v i) (v q) k A (Y q) (Y i \ A) := by
  by_contra! none
  let picks : FilterClaims I G := fun Y i q A ↦ ¬ SplitGap (v i) (v q) k A (Y q) (Y i \ A)
  have avail : Available u k picks := fun Y hy po paid i b ↦ none Y hy po paid i b
  obtain ⟨F,ref,paid,ne,rows⟩ := return_rows hu avail no
  obtain ⟨i,a,mn⟩ := Set.Finite.exists_minimalFor (fun l ↦ v l (F l))
    (Raisable u F) (by toFinite_tac) ne
  obtain ⟨Y,hy,po,base,bad,_,top⟩ := rows i a
  obtain ⟨q,b,A,cl,skip⟩ := ref.next hu avail paid hy po base bad
  obtain ⟨X,_,_,_,fail,_,bound⟩ := rows q b
  obtain ⟨diff,sub,sz,gain⟩ := cl
  have lo : v i (F i) ≤ v q (Y q) := by
    have low : v i (F i) ≤ v q (F q) := le_of_not_gt fun h ↦ h.not_ge (mn b h.le)
    exact low.trans ((ord _ _ _).mp (base q))
  have non : (Y q).Nonempty := by
    have := fail_large hu fail
    have := (quota_zero (hu q) hk).forces (hu q) (fail_large hu fail)
      (fun D d ↦ (bound D (.inl d)).trans (base q))
    exact (ncard_pos (by toFinite_tac)).mp this
  have apart : Disjoint (Y i) (Y q) := disjoint_left.mpr fun _ z y ↦ diff (hy.1 z y)
  have := fail_large hu bad
  have := ncard_sdiff_add_ncard_of_subset sub
  apply skip
  refine ⟨(ncard_pos (by toFinite_tac)).mp (by omega),non,by omega,
    apart.mono_left sub,disjoint_left.mpr (fun _ z y ↦ y.2 z),
    apart.symm.mono_right sdiff_subset,lt_of_not_ge (fun h ↦ gain.not_ge ((ord _ _ _).mpr h)),
    ?_,?_⟩
  · intro P t
    rw [union_sdiff_cancel sub] at t
    exact ((ord _ _ _).mp (top P (.inl t))).trans lo
  rw [union_comm]
  exact ((ord _ _ _).mp (top _ (.inr ⟨q,A,⟨diff,sub,sz,gain⟩,skip,.inl rfl⟩))).trans lo

theorem normalized_gap (hu : ∀ l, StrictMono (u l)) (hk : 0 < k)
    (v : I → Set G → L) (ord : ∀ l A B, u l A ≤ u l B ↔ v l A ≤ v l B)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    ∃ i q, i ≠ q ∧ ∃ A C D, SplitGap (v i) (v q) k A C D := by
  obtain ⟨Y,_,_,_,i,bad,all⟩ := uniform_gaps hu hk v ord no
  obtain ⟨q,A,h⟩ := failed_claim hu bad
  exact ⟨i,q,h.1,A,_,_,all q A h⟩

theorem no_split_gap (hu : ∀ l, StrictMono (u l)) (hk : 0 < k)
    (v : I → Set G → L) (ord : ∀ l A B, u l A ≤ u l B ↔ v l A ≤ v l B)
    (test : ∀ i q, i ≠ q → ∀ A C D, ¬ SplitGap (v i) (v q) k A C D) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_contra no
  obtain ⟨i,q,diff,A,C,D,g⟩ := normalized_gap hu hk v ord no
  exact test i q diff A C D g

/-- For every ordered pair the packages on which the second score
is strictly higher must form an intersecting family. -/
theorem intersecting_scores (hu : ∀ l, StrictMono (u l))
    (v : I → Set G → L) (ord : ∀ l A B, u l A ≤ u l B ↔ v l A ≤ v l B)
    (meet : ∀ i q, i ≠ q → ∀ A C, A.Nonempty → C.Nonempty →
      v i A < v q A → v i C < v q C → (A ∩ C).Nonempty) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 1 u Y := by
  refine no_split_gap hu (by omega) v ord ?_
  intro i q diff A C D h
  have strict : StrictMono (v i) :=
    fun _ _ p ↦ lt_of_not_ge fun g ↦ (hu i p).not_ge ((ord _ _ _).mpr g)
  obtain ⟨a,c⟩ := h.both strict (by omega)
  obtain ⟨x,g,z⟩ := meet i q diff A C h.first h.second a c
  exact disjoint_left.mp h.ac g z

/-- No bound on m or n and no restriction on the size of the bonuses. -/
theorem bonus_one (hu : ∀ i, StrictMono (u i)) (w : Set G → R)
    (up : ∀ i A, w A ≤ u i A)
    (meet : ∀ i A B, w A < u i A → w B < u i B → (A ∩ B).Nonempty) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 1 u Y := by
  refine intersecting_scores hu u (fun _ _ _ ↦ Iff.rfl) ?_
  exact fun i q _ A B _ _ a b ↦ meet q A B ((up i A).trans_lt a) ((up i B).trans_lt b)

theorem discount_one (hu : ∀ i, StrictMono (u i)) (w : Set G → R)
    (down : ∀ i A, u i A ≤ w A)
    (meet : ∀ i A B, u i A < w A → u i B < w B → (A ∩ B).Nonempty) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 1 u Y := by
  refine intersecting_scores hu u (fun _ _ _ ↦ Iff.rfl) ?_
  exact fun i q _ A B _ _ a b ↦ meet i A B (a.trans_le (down q A)) (b.trans_le (down q B))

end FairMany
