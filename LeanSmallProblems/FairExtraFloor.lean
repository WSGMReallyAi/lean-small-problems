module

public import LeanSmallProblems.FairRankCut

/-! Permit full trades only at the smallest possible failure size.
Only the lowest-ranked singleton can trigger a full trade. -/
@[expose] public section
namespace FairMany
open Set Growing

variable {I G R L : Type*} [LinearOrder R] [LinearOrder L] [Finite I] [Finite G]
  {u : I → Set G → R} {k : ℕ} {F Y : I → Set G} {i : I} {w : G → L}

namespace Growing

def AtEdge (w : G → L) (k : ℕ) : FilterClaims I G := fun Y i _ A ↦
  (Y i).ncard = k + 1 ∧ ∀ x ∈ A, ∀ y ∈ Y i, w x ≤ w y

structure EdgeRow (u : I → Set G → R) (w : G → L) (k : ℕ) (F : I → Set G)
    (i : I) (Y : I → Set G) : Prop where
  part : Partitioned Y
  po : Efficient u Y
  base : Meets u F Y
  bad : Fails u Y k (Y i)
  limit : ∀ P, ReturnOption (AtEdge w k) u Y k i P → u i P ≤ u i (F i)

omit [Finite I] in
/-- If the failed package has only k + 1 goods, the claimant takes one
and the owner gets the entire old package of the claimant in exchange.
At larger sizes take a proper subset directly. -/
theorem EdgeRow.extra (h : EdgeRow u w k F i Y) (hu : ∀ l, StrictMono (u l)) (hk : 0 < k)
    (paid : Paid u k F) :
    ∃ C, C.ncard = k + 1 ∧ u i C ≤ u i (F i) := by
  have large := fail_large hu h.bad
  by_cases e : (Y i).ncard = k + 1
  · obtain ⟨x,mem,mn⟩ := Set.Finite.exists_minimalFor w (Y i) (by toFinite_tac)
      ((ncard_pos (by toFinite_tac)).mp (by omega))
    let A : Set G := {x}
    have sub : A ⊆ Y i := singleton_subset_iff.mpr mem
    have one : A.ncard = 1 := ncard_singleton _
    have bad := threat (fun l ↦ le_refl (u l (Y l))) h.bad e sub one.ge
    unfold Safe at bad
    push Not at bad
    obtain ⟨q,gain⟩ := bad
    have ne : i ≠ q := fun z ↦ gain.not_ge ((hu q).monotone (by rwa [← z]))
    have cl : Claim u Y k i q A := ⟨ne,sub,by omega,gain⟩
    have pick : AtEdge w k Y i q A := by
      refine ⟨e,?_⟩
      rintro z (rfl : z = x) y a
      exact le_of_not_gt fun g ↦ g.not_ge (mn a g.le)
    have top := h.limit _ (.inr ⟨q,A,cl,pick,.inl rfl⟩)
    have d : Disjoint (Y i \ A) (Y q) :=
      disjoint_left.mpr fun _ a b ↦ cl.1 (h.part.1 a.1 b)
    have pos := (paid.up h.base).quota hu (quota_zero (hu q) hk)
    have := ncard_sdiff_add_ncard_of_subset cl.2.1
    have := cl.2.2.1
    obtain ⟨C,sub,_,c⟩ := exists_subset_ncard_eq
      (show k + 1 ≤ ((Y i \ A) ∪ Y q).ncard by rw [ncard_union_eq d]; omega)
    exact ⟨C,c,((hu i).monotone sub).trans top⟩
  obtain ⟨C,sub,_,c⟩ := exists_subset_ncard_eq large
  exact ⟨C,c,h.limit C (.inl ⟨sub,fun t ↦ by have := ncard_le_ncard t; omega⟩)⟩

omit [Finite I] in
lemma EdgeRow.low_single (h : EdgeRow u w k F i Y) (hu : ∀ l, StrictMono (u l)) (hk : 2 ≤ k)
    {x : G} (a : x ∈ Y i) : u i {x} < u i (F i) := by
  have := fail_large hu h.bad
  obtain ⟨C,sub,p,c⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr a)
    (by rw [ncard_singleton]; omega : ({x} : Set G).ncard ≤ 2) (by omega)
  exact (hu i (show {x} ⊂ C from ⟨sub,fun b ↦ by
    have := ncard_le_ncard b; rw [ncard_singleton] at this; omega⟩)).trans_le
    (h.limit C (.inl ⟨p,fun b ↦ by have := ncard_le_ncard b; omega⟩))

variable [Nonempty I]

/-- At a frozen coordinate there can be no direct return with a spare.
Consequently every active row must be at size k + 1, with a singleton
desired by another active agent. The least minimum rank rules this out. -/
theorem edge_rows (hu : ∀ l, StrictMono (u l)) (hk : 0 < k)
    (w : G → L) (ord : ∀ i x (C : Set G), C.ncard = k + 1 → (∀ y ∈ C, w x ≤ w y) →
      ∃ D, D ⊂ C ∧ u i {x} ≤ u i D)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    ∃ F, ∃ M : I → I → Set G, Paid u k F ∧ ∀ i, EdgeRow u w k F i (M i) := by
  classical
  obtain ⟨F,ref,pay,ne,rows⟩ := filtered_rows hu (AtEdge w k) no
  have pick (l) (a : l ∈ Raisable u F) : ∃ Y, EdgeRow u w k F l Y := by
    obtain ⟨Y,p,o,v,b,_,t⟩ := rows l a
    exact ⟨Y,p,o,v,b,t⟩
  choose! M row using pick
  have active : ∀ l, l ∈ Raisable u F := by
    by_contra frozen
    have best (l) (a : l ∈ Raisable u F) : ∃ x ∈ M l l, ∀ y ∈ M l l, w x ≤ w y := by
      have pos := fail_large hu (row l a).bad
      obtain ⟨x,g,mx⟩ := Set.Finite.exists_minimalFor w (M l l) (by toFinite_tac)
        ((ncard_pos (by toFinite_tac)).mp (by omega))
      exact ⟨x,g,fun y h ↦ le_of_not_gt fun e ↦ e.not_ge (mx h e.le)⟩
    have : Nonempty G := by
      obtain ⟨j,z⟩ := ne
      exact ⟨(best j z).choose⟩
    choose! x mem top using best
    obtain ⟨i,a,mn⟩ := Set.Finite.exists_minimalFor (fun l ↦ w (x l))
      (Raisable u F) (by toFinite_tac) ne
    have h := row i a
    obtain ⟨q,d,A,cl,size⟩ := (ref.progress hu h.part h.po h.base h.bad).resolve_left frozen
    obtain ⟨sz,low⟩ := size
    obtain ⟨y,rfl⟩ := ncard_eq_one.mp (show A.ncard = 1 by have := cl.2.2.1; omega)
    have le : w (x i) ≤ w (x q) := le_of_not_gt fun g ↦ g.not_ge (mn d g.le)
    have big := fail_large hu (row q d).bad
    obtain ⟨C,sub,_,cnt⟩ := exists_subset_ncard_eq big
    obtain ⟨D,g,cmp⟩ := ord q y C cnt fun z b ↦
      (low y rfl _ (mem i a)).trans (le.trans (top q d z (sub b)))
    exact cl.2.2.2.not_ge (cmp.trans (((row q d).limit _ (.inl
      (g.trans_subset sub))).trans (h.base q)))
  exact ⟨F,M,pay,fun i ↦ row i (active i)⟩

end Growing
end FairMany
