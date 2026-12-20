module

public import LeanSmallProblems.FairPoolRealize

/-! When private items stay home, a positive common endowment forces
both members to attain level three. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {C : Set G} {X : I × Bool → Set G}

lemma two_strict {J V : Type*} [LinearOrder V] {u : J → Set G → V} {Z : J → Set G}
    {j l : J} {A B : Set G} (ne : j ≠ l) (p : Feasible Z) (po : Efficient u Z)
    (d : Disjoint A B) (a : A ⊆ Z j ∪ Z l) (b : B ⊆ Z j ∪ Z l)
    (x : u j (Z j) < u j A) (y : u l (Z l) < u l B) : False := by
  classical
  let Y i := if i = j then A else if i = l then B else Z i
  have left : Y j = A := by simp [Y]
  have right : Y l = B := by simp [Y,ne.symm]
  have loc {i t} (h : t ∈ Y i) :
      (i = j ∧ t ∈ A) ∨ (i = l ∧ t ∈ B) ∨ (i ≠ j ∧ i ≠ l ∧ t ∈ Z i) := by
    unfold Y at h
    split at h
    · exact .inl ⟨by assumption,h⟩
    split at h
    · exact .inr (.inl ⟨by assumption,h⟩)
    exact .inr (.inr ⟨by assumption,by assumption,h⟩)
  have no {i t} (h : i ≠ j ∧ i ≠ l ∧ t ∈ Z i) (k : t ∈ Z j ∪ Z l) : False :=
    k.elim (fun q ↦ h.1 (p h.2.2 q)) (fun q ↦ h.2.1 (p h.2.2 q))
  have f : Feasible Y := by
    intro i m t s h
    rcases loc s with ⟨rfl,q⟩|⟨rfl,q⟩|v <;> rcases loc h with ⟨e,w⟩|⟨e,w⟩|z
    · exact e.symm
    · exact False.elim (disjoint_left.mp d q w)
    · exact False.elim (no z (a q))
    · exact False.elim (disjoint_left.mp d w q)
    · exact e.symm
    · exact False.elim (no z (b q))
    · exact False.elim (no v (a w))
    · exact False.elim (no v (b w))
    exact p v.2.2 z.2.2
  have w (i) : u i (Z i) ≤ u i (Y i) := by
    by_cases e : i = j
    · rw [e,left]; exact x.le
    by_cases v : i = l
    · rw [v,right]; exact y.le
    simp [Y,e,v]
  exact x.not_ge (by simpa only [left] using po Y f w j)

variable [Finite G] (P : PairBlock G k) {A B : Set G}

lemma fair_cap (i : Bool) (d : Disjoint A B)
    (fair : ∃ E ⊆ A, E.ncard ≤ k ∧ P.pooled C (!i) (A \ E) ≤ P.pooled C (!i) B) :
    P.rank C i A < 5 := by
  by_contra! h
  have top := P.from_view sdiff_subset (P.level_five h)
  obtain ⟨E,_,size,t⟩ := fair
  have sub : P.T (!i) \ E ⊆ (A \ E) ∩ P.T (!i) := fun _ e ↦ ⟨⟨top e.1,e.2⟩,e.1⟩
  have high : 4 ≤ P.rank C (!i) (A \ E) := by
    apply P.high
    rw [P.view_count]
    apply le_trans _ (ncard_le_ncard sub)
    have := ncard_le_ncard_sdiff_add_ncard (P.T (!i)) E
    rw [P.t_size] at this
    omega
  exact (P.no_top d top).not_ge (P.high_raw (high.trans (P.rank_le t)))

lemma force_three {j : I} (s : Supply D C) (p : Feasible X)
    (po : Efficient (exchangeable D C) X) (fair : EF k (exchangeable D C) X)
    (keep : (D j).M ⊆ X (j, true) ∪ X (j, false))
    (pos : ((X (j, true) ∪ X (j, false)) ∩ C).Nonempty) (i : Bool) :
    (D j).rank C i (X (j,i)) = 3 := by
  have dis (b : Bool) : Disjoint (X (j,b)) (X (j,!b)) :=
    disjoint_left.mpr fun _ h t ↦ by simpa using congrArg Prod.snd (p h t)
  have low (b) := (D j).fair_cap b (dis b) (fair (j,!b) (j,b))
  have min (b : Bool) : 3 ≤ (D j).rank C b (X (j,b)) := by
    by_contra! lt
    obtain ⟨x,h,t⟩ := pos
    have out : x ∉ (D j).M := fun q ↦ disjoint_left.mp (s.sep j) q t
    have e : X (j,b) ∪ X (j,!b) = X (j, true) ∪ X (j, false) := by
      cases b <;> simp [union_comm]
    let L := insert x ((D j).W b)
    have a : 3 ≤ (D j).rank C b L := by
      apply (D j).token
      exact insert_subset_iff.mpr ⟨((D j).view_token (s.mark j)).mpr
        ⟨x,mem_insert _ _,t⟩,(subset_insert _ _).trans ((D j).view_sub _ _)⟩
    have r : (D j).rank C (!b) ((D j).T b) = 5 := by
      apply (D j).top
      rw [Bool.not_not]
      exact (D j).view_sub _ _
    refine two_strict (j := (j,b)) (l := (j,!b)) (by simp) p po ?_ ?_ ?_
      ((D j).rank_gain (lt.trans_le a)) ((D j).rank_gain ((low (!b)).trans_eq r.symm))
    · apply disjoint_left.mpr
      rintro _ (rfl|w) u
      · exact out u.1
      exact u.2 w
    · rw [e]; exact insert_subset_iff.mpr ⟨h,((D j).sub b).trans keep⟩
    rw [e]; exact sdiff_subset.trans keep
  have no : (D j).rank C i (X (j,i)) < 4 := by
    by_contra! h
    have top := (D j).high_three (s.mark j) (s.sep j) i (dis i) h (min (!i))
    have wing := (D j).from_view ((D j).sub (!i))
      (insert_subset_iff.mp ((D j).level_three top.2.1)).2
    have small := (D j).other (!i) wing (dis i).symm
    rw [Bool.not_not] at small
    have t := (D j).below_high i (A := (D j).view C (X (j,i))) (low i)
      (by rw [(D j).view_count]; omega)
    exact h.not_gt t
  exact le_antisymm (by omega) (min i)

end FairMany.PairBlock
