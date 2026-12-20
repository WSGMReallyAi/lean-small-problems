module

public import LeanSmallProblems.FairFlowFill

/-! A sufficient condition for impossibility with arbitrary groups.
Each group can meet its current grades privately. One group can
strictly improve all its members using a common reserve. -/
@[expose] public section
namespace FairMany.Reserve
open Set

variable {A I G : Type*}

noncomputable def value (v : A → Set G → ℕ) (i : A) (B : Set G) : ℕ ×ₗ ℕ :=
  toLex (v i B,B.ncard)

lemma gain {v : A → Set G → ℕ} {i : A} {B D : Set G} (h : v i B < v i D) :
    value v i B < value v i D := Prod.Lex.toLex_lt_toLex.mpr (.inl h)

lemma strict [Finite G] {v : A → Set G → ℕ} {i : A} (m : Monotone (v i)) :
    StrictMono (value v i) := by
  intro B D h
  rcases (m h.1).eq_or_lt with e|l
  · exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨e,ncard_lt_ncard h⟩)
  exact gain l

/-- A private replacement only has to meet the original grade.
Ordinary goods can be reassigned later to preserve the total size. -/
def Ready (v : A → Set G → ℕ) (X : A → Set G) (g : A → I)
    (M : I → Set G) (C : Set G) (j : I) :=
  (∃ P : A → Set G, Feasible P ∧ ∀ i, g i = j →
    P i ⊆ M j ∧ v i (X i) ≤ v i (P i) ∧ (P i).ncard ≤ (X i).ncard) ∧
  (∃ Q : A → Set G, Feasible Q ∧ ∀ i, g i = j →
    Q i ⊆ M j ∪ C ∧ v i (X i) < v i (Q i))

variable [Fintype A] [Finite G] {X : A → Set G} {v : A → Set G → ℕ}

/-- If a group can gain strictly within its aggregate size, everyone
outside the group can be compensated simultaneously. -/
theorem overloaded [DecidableEq I] {g : A → I} {M : I → Set G} {C : Set G} {a : I}
    (m : ∀ i, Monotone (v i)) (apart : ∀ ⦃j l⦄, j ≠ l → Disjoint (M j) (M l))
    (sep : ∀ j, Disjoint (M j) C) (p : Partitioned X) (po : Efficient (value v) X)
    (ok : ∀ j, Ready v X g M C j) (hit : ∃ i, g i = a)
    (big : (M a ∪ C).ncard ≤ ∑ i with g i = a, (X i).ncard) : False := by
  classical
  choose P f h using fun j ↦ (ok j).1
  obtain ⟨Q,r,t⟩ := (ok a).2
  let B (i : A) := if g i = a then Q i else P (g i) i
  let n (i : A) := if g i = a then (Q i).ncard else (X i).ncard
  have weak (i : A) := h (g i) i rfl
  have dis : Feasible B := by
    intro i j x u w
    unfold B at u w
    split at u <;> rename_i ei <;> split at w <;> rename_i ej
    · exact r u w
    · exact False.elim (disjoint_left.mp (disjoint_union_right.mpr
        ⟨apart ej,sep (g j)⟩) ((weak j).1 w) ((t i ei).1 u))
    · exact False.elim (disjoint_left.mp (disjoint_union_right.mpr
        ⟨apart ei,sep (g i)⟩) ((weak i).1 u) ((t j ej).1 w))
    by_cases d : g i = g j
    · rw [d] at u; exact f _ u w
    exact False.elim (disjoint_left.mp (apart d) ((weak i).1 u) ((weak j).1 w))
  have lo (i) : (B i).ncard ≤ n i := by
    unfold B n
    split
    · exact le_rfl
    exact (h _ _ rfl).2.2
  have cap : ∑ i, n i ≤ Nat.card G := by
    let R (i : A) := if g i = a then Q i else ∅
    have sub (i) : R i ⊆ M a ∪ C := by
      unfold R; split
      · exact (t i ‹_›).1
      exact empty_subset _
    have rr : Feasible R := by
      have inc (i) : R i ⊆ Q i := by unfold R; split <;> simp
      exact fun i j _ u w ↦ r (inc i u) (inc j w)
    have c := (ncard_le_ncard (iUnion_subset sub)).trans big
    rw [← rr.sum_sizes] at c
    rw [← p.sum_sizes,← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i ↦ g i = a) (fun i ↦ (X i).ncard)]
    refine le_trans ?_ (Nat.add_le_add_right c _)
    rw [Finset.sum_filter,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by by_cases e : g i = a <;> simp [R,n,e]
  obtain ⟨Y,y,s,b⟩ := dis.fill_sizes n lo cap
  have better (i) (e : g i = a) : value v i (X i) < value v i (Y i) := by
    apply gain
    apply (t i e).2.trans_le
    apply m i
    simpa [B,e] using s i
  have pay (i) : value v i (X i) ≤ value v i (Y i) := by
    by_cases e : g i = a
    · exact (better i e).le
    have l := (weak i).2.1.trans (m i (show P (g i) i ⊆ Y i by simpa [B,e] using s i))
    rcases l.eq_or_lt with q|q
    · exact Prod.Lex.toLex_le_toLex.mpr (.inr ⟨q,by rw [b]; simp [n,e]⟩)
    exact (gain q).le
  obtain ⟨i,e⟩ := hit
  exact (better i e).not_ge (po Y y pay i)


omit [Fintype A] in
/-- The aggregate budget is independent of the sizes of the groups.
The reserve may be any nonempty set, with a corresponding cost per group. -/
theorem bound [Finite A] [Fintype I] {g : A → I} {M : I → Set G} {C : Set G}
    (m : ∀ i, Monotone (v i)) (apart : ∀ ⦃j l⦄, j ≠ l → Disjoint (M j) (M l))
    (sep : ∀ j, Disjoint (M j) C) (p : Partitioned X) (po : Efficient (value v) X)
    (ok : ∀ j, Ready v X g M C j) (onto : Function.Surjective g) :
    Nat.card G + Fintype.card I ≤ ∑ j, (M j ∪ C).ncard := by
  classical
  let := Fintype.ofFinite A
  have each (a) : (∑ i with g i = a, (X i).ncard) + 1 ≤ (M a ∪ C).ncard :=
    lt_of_not_ge (overloaded m apart sep p po ok (onto a))
  have t := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ each i)
  rw [Finset.sum_add_distrib,Finset.sum_fiberwise _ g,p.sum_sizes] at t
  simpa using t

end FairMany.Reserve
