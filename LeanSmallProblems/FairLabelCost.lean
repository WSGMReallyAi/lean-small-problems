module

public import LeanSmallProblems.FairPoolMinimum

/-! Each pair now recognizes just its own label. Labels may coincide
on any fibers and some goods may have no interested pair. -/
@[expose] public section
namespace FairMany.PairBlock
open Set

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {C : Set G}
  {X : I × Bool → Set G} {a b : I} {i : Bool}

lemma Supply.unique_core (s : Supply D C) {x : G} {j l : I × Bool}
    (p : x ∈ core D j) (q : x ∈ core D l) (ne : j.1 ≠ l.1) : x = (D j.1).z := by
  rcases p with h|h
  · exact h
  rcases q with e|t
  · exact False.elim (disjoint_left.mp (s.sep _) h (e.symm ▸ s.mark l.1))
  exact False.elim (disjoint_left.mp (s.apart ne) h t)

variable [Finite G]

lemma cheaper (P : PairBlock G k) (hk : 0 < k) (i : Bool) {A B : Set G}
    (z : P.z ∈ A) (sub : B ⊆ P.M) (small : A.ncard + B.ncard < 2 * k + 3) :
    ∃ S ⊆ P.M, P.Improves i A B S ∧ S.ncard ≤ A.ncard + B.ncard + 2 * k := by
  have p := P.token_cost z
  by_cases l : A.ncard ≤ k+1
  · have low : P.level i A < 1 := by
      apply P.value_zero hk i (by omega)
      intro w
      have c := ncard_le_ncard (subset_inter w (P.sub i))
      rw [P.small,← localSize] at c
      omega
    obtain ⟨U,u,t⟩ := exists_subset_card_eq (s := P.M \ B) (n := A.ncard) (by
      have := ncard_sdiff_add_ncard_of_subset sub
      rw [P.size] at this; omega)
    have d : Disjoint U B := disjoint_sdiff_left.mono_left u
    have win : P.score i A < P.score i U := by
      rcases (show P.level i A ≤ P.level i U by omega).eq_or_lt with e|e
      · refine Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨e,Prod.Lex.toLex_lt_toLex.mpr
          (.inl ?_)⟩)
        rw [inter_eq_self_of_subset_left (u.trans sdiff_subset),t]
        exact p
      exact P.gain i e
    exact ⟨U ∪ B,union_subset (u.trans sdiff_subset) sub,⟨U,B,subset_union_left,
      subset_union_right,d,win.le,le_rfl,.inl win⟩,by rw [ncard_union_eq d,t]; omega⟩
  obtain ⟨U,u,t⟩ := exists_subset_card_eq (s := P.T i \ B) (n := 2 * k+2) (by
    have := ncard_le_ncard_sdiff_add_ncard (P.T i) B
    rw [P.t_size] at this; omega)
  have high : 4 ≤ P.level i U := P.high i (by
    rw [count,inter_eq_self_of_subset_left (u.trans sdiff_subset),t])
  have win := P.gain i ((P.level_low hk i (A := A) (by omega)).trans_le high)
  have d : Disjoint U B := disjoint_sdiff_left.mono_left u
  exact ⟨U ∪ B,union_subset (u.trans (sdiff_subset.trans sdiff_subset)) sub,
    ⟨U,B,subset_union_left,subset_union_right,d,win.le,le_rfl,.inl win⟩,
    by rw [ncard_union_eq d,t]; omega⟩

variable [Finite I]

lemma Supply.release (s : Supply D C) (hk : 0 < k) (w : Weak D X)
    (z : (D a).z ∈ X (a, i)) :
    mass X a ≤ 4 * k + 3 ∧ ∃ S ⊆ (D a).M, (D a).Offer (fun j ↦ X (a,j)) S ∧
      S.ncard ≤ mass X a + 2 * k := by
  obtain ⟨p,po,fair⟩ := w
  have miss := must_lose p po fair z
  have sub := no_transit_of_unique (fun _ _ _ ↦ s.unique_core) p po miss
  have no : X (a,!i) ⊆ (D a).M := by
    intro x t
    exact (mem_insert_iff.mp (sub (!i) t)).resolve_left fun e ↦
      by
        have v : (!i) = i := congrArg Prod.snd (p.1 t (show x ∈ X (a, i) from e.symm ▸ z))
        simp at v
  have dis : Disjoint (X (a, i)) (X (a,!i)) :=
    disjoint_left.mpr fun _ l r ↦ by simpa using congrArg Prod.snd (p.1 l r)
  have gap : ¬ (D a).M ⊆ X (a, i) ∪ X (a,!i) := by
    cases i <;> simpa [union_comm] using miss
  have eq : mass X a = (X (a, i)).ncard + (X (a,!i)).ncard := by
    cases i <;> simp [mass,add_comm]
  constructor
  · have c := ncard_lt_ncard (show X (a, i) ∪ X (a,!i) ⊂ insert (D a).z (D a).M from
      ⟨union_subset (sub i) (sub (!i)),fun e ↦ gap ((subset_insert _ _).trans e)⟩)
    rw [ncard_union_eq dis,ncard_insert_of_notMem (D a).outside,(D a).size] at c
    omega
  by_cases small : mass X a < 2 * k + 3
  · obtain ⟨S,h,t,c⟩ := (D a).cheaper hk i z no (by omega)
    exact ⟨S,h,offer (i := i) t,by omega⟩
  have low (j : Bool) := (D a).fair_low j (A := X (a,j)) (B := X (a,!j))
    (disjoint_left.mpr fun _ l r ↦ by simpa using congrArg Prod.snd (p.1 l r))
    (fair (a,!j) (a,j))
  exact ⟨_,Subset.rfl,offer (i := i) ((D a).surrender i dis gap (low i) (low (!i)) no),
    by rw [(D a).size]; omega⟩

end FairMany.PairBlock
