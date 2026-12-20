module

public import LeanSmallProblems.FairCloneVacancy

/-! Return the original goods to the participants without majorities. -/
@[expose] public section
namespace FairMany.Clone
open Set Sum Reserve Function
variable {G H S I : Type} {k n : ℕ}
variable [Finite G] [Finite H] [Finite S] [Finite I]
  {P : Seed G k n} {F : Deck G H S k} {b : I} {X : I → Set (G ⊕ H)}

namespace Trial

theorem clean (d : Trial P F b X) (x : G) : ∃ i, i ∉ winners F b X ∧ x ∈ base (X i) := by
  classical
  let := Fintype.ofFinite I
  by_contra! miss
  let W := winners F b X
  let R i := if i ∈ W then ∅ else base (X i)
  have sub (i) : R i ⊆ base (X i) := by unfold R; split <;> simp
  have free (i) : x ∉ R i := by
    unfold R; split
    · simp
    exact miss i ‹_›
  have f : Feasible R := fun i j _ u v ↦ d.part.1 (sub i u) (sub j v)
  have room : ∃ i, i ∉ W ∧ (R i).ncard < (X i).ncard := by
    by_contra! no
    have each (i) : (X i).ncard ≤ (R i).ncard + if i ∈ W then 2*k else 0 := by
      split
      · exact (d.cap ‹_›).trans (Nat.le_add_left _ _)
      exact no i ‹_›
    have lt : (⋃ i, R i).ncard < Nat.card G := by
      rw [← ncard_univ]
      exact ncard_lt_ncard ⟨subset_univ _,fun h ↦ by
        obtain ⟨i,u⟩ := mem_iUnion.mp (h (mem_univ x))
        exact free i u⟩
    have e : Finset.univ.filter (· ∈ W) = W.toFinset := by ext; simp
    have z := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ each i)
    rw [d.part.sum_sizes,Nat.card_sum,Finset.sum_add_distrib,f.sum_sizes,
      ← Finset.sum_filter,e,Finset.sum_const,smul_eq_mul,← ncard_eq_toFinset_card',
      show W.ncard = Nat.card S from d.saturated] at z
    exact (Nat.add_lt_add_of_lt_of_le lt F.count).not_ge z
  obtain ⟨i,l,small⟩ := room
  let T j := if j = i then insert x (R i) else R j
  have inc (j) : R j ⊆ T j := by unfold T; split <;> subst_vars <;> simp
  have fix {j y} (u : y ∈ T j) : (j = i ∧ y = x) ∨ y ∈ R j := by
    unfold T at u
    split at u
    · subst j; exact u.imp (fun h ↦ ⟨rfl,h⟩) id
    exact .inr u
  have good : Feasible T := by
    intro a b y u v
    rcases fix u with ⟨rfl,rfl⟩|r <;> rcases fix v with ⟨q,t⟩|s
    · exact q.symm
    · exact False.elim (free _ s)
    · exact False.elim (free _ (t ▸ r))
    exact f r s
  obtain ⟨a,u⟩ := (ncard_pos (toFinite W)).mp (by
    rw [show W.ncard = Nat.card S from d.saturated]
    have : Nonempty S := ⟨F.first⟩
    exact Nat.card_pos)
  have keep (j) (_ : j ∉ W) : (T j).ncard ≤ (X j).ncard := by
    unfold T; split
    · subst j; exact (ncard_insert_le _ _).trans small
    exact (ncard_le_ncard (sub j)).trans (base_le _)
  obtain ⟨Y,y,len,w,q⟩ := pack F u d.saturated.le good (fun j ↦ (X j).ncard)
    (fun j t ↦ (d.win t).2) keep d.part.sum_sizes.le
  have more (j) (h : j ∉ W) : base (X j) ⊆ base (Y j) := by
    have e : R j = base (X j) := ite_eq_right h
    exact e.symm.subset.trans ((inc j).trans (q j h))
  have strict : base (X i) ⊂ base (Y i) := by
    refine ⟨more i l,fun h ↦ miss i l (h (q i l ?_))⟩
    simp [T]
  have gain' : value (level P F b) i (X i) < value (level P F b) i (Y i) :=
    gain ((plain l P).trans_lt (((P.mono _) strict).trans_le (level_base _ _ _ _ _)))
  exact gain'.not_ge (d.po Y y (fun j ↦ d.preserve j (len j).ge
    (fun h ↦ (w j h).1) (more j)) i)

end Trial
end FairMany.Clone
