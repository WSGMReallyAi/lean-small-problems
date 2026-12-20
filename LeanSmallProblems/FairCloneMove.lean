module

public import LeanSmallProblems.FairCloneTrial

/-! A copy can take a spare block, or turn its own majority into a whole block. -/
@[expose] public section
namespace FairMany.Clone
open Set Sum Reserve
variable {G H S I : Type} [Finite G] [Finite H] [Finite S] [Finite I] {k n : ℕ}
  {P : Seed G k n} {F : Deck G H S k} {b : I} {X : I → Set (G ⊕ H)}

namespace Trial

lemma preserve {Y : I → Set (G ⊕ H)} (d : Trial P F b X) (i : I)
    (n : (X i).ncard ≤ (Y i).ncard)
    (w : i ∈ winners F b X → Wins F (Y i))
    (l : i ∉ winners F b X → base (X i) ⊆ base (Y i)) :
    value (level P F b) i (X i) ≤ value (level P F b) i (Y i) := by
  have u : level P F b i (X i) ≤ level P F b i (Y i) := by
    by_cases h : i ∈ winners F b X
    · exact (d.win h).1.trans_le (level_win P F h.1 (w h))
    exact (plain h P).trans_le (((P.mono _).monotone (l h)).trans (level_base _ _ _ _ _))
  exact Prod.Lex.toLex_le_toLex.mpr (u.eq_or_lt.elim (fun e ↦ .inr ⟨e,n⟩) Or.inl)

omit [Finite I] in
lemma change_sum [Fintype I] [DecidableEq I] (x : I → ℕ) {a : I}
    (e : a ≠ b) {r t : ℕ} (h : r + t ≤ x a + x b) :
    (∑ i, if i = a then r else if i = b then t else x i) ≤ ∑ i, x i := by
  have u (i) : (if i = a then r else if i = b then t else x i) +
      (if i = a then x a else 0) + (if i = b then x b else 0) =
      x i + (if i = a then r else 0) + (if i = b then t else 0) := by
    split_ifs <;> grind
  have z := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ u i)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at z
  omega

theorem promote (d : Trial P F b X) {a : I} (e : a ≠ b)
    (cap : (insert a (winners F b X)).ncard ≤ Nat.card S)
    {r t : ℕ} (big : k + 1 ≤ r) (up : a ∈ winners F b X → 2 * k + 1 ≤ r)
    (cost : r + t ≤ (X a).ncard + (X b).ncard) {B : Set G}
    (baseB : base (X b) ⊆ B) (sizeB : B.ncard ≤ t)
    (pay : (X b).ncard ≤ t ∨ base (X b) ⊂ B)
    (free : ∀ i, Low F b X i → i ≠ a → Disjoint B (base (X i))) : False := by
  classical
  let := Fintype.ofFinite I
  let U := insert a (winners F b X)
  let n i := if i = a then r else if i = b then t else (X i).ncard
  let R i := if i = b then B else if i ∈ U then ∅ else base (X i)
  have rb : R b = B := by simp [R]
  have away {i} (h : i ∉ U) (v : i ≠ b) : R i = base (X i) := by simp [R,v,h]
  have clash {i x} (v : i ≠ b) (z : x ∈ R i) : x ∈ base (X i) ∧ x ∉ B := by
    by_cases u : i ∈ U
    · simp [R,v,u] at z
    rw [away u v] at z
    exact ⟨z,fun q ↦ disjoint_left.mp (free i ⟨v,fun w ↦ u (.inr w)⟩
      (fun w ↦ u (.inl w))) q z⟩
  have f : Feasible R := by
    intro i j x z y
    by_cases u : i = b
    · subst i; rw [rb] at z
      exact by_contra fun h ↦ (clash (Ne.symm h) y).2 z
    by_cases v : j = b
    · subst j; rw [rb] at y
      exact False.elim ((clash u z).2 y)
    exact d.part.1 (clash u z).1 (clash v y).1
  have need (i) (h : i ∈ U) : k+1 ≤ n i := by
    rcases h with h|h
    · subst i; simpa [n] using big
    unfold n; split
    · exact big
    rw [ite_eq_right h.1]; exact (d.win h).2
  have keep (i) (h : i ∉ U) : (R i).ncard ≤ n i := by
    have v : i ≠ a := fun w ↦ h (.inl w)
    by_cases l : i = b
    · subst i; simpa [rb,n,v] using sizeB
    rw [away h l]; simpa [n,v,l] using base_le (X i)
  obtain ⟨Y,y,len,win,rest⟩ := pack F (a := a) (mem_insert _ _) cap f n need keep
    ((change_sum (fun i ↦ (X i).ncard) e cost).trans_eq d.part.sum_sizes)
  have gainA : value (level P F b) a (X a) < value (level P F b) a (Y a) := by
    apply gain
    have w := win a (mem_insert _ _)
    by_cases u : a ∈ winners F b X
    · rw [(d.win u).1,level_full P F e (w.2 rfl (by simpa [n] using up u))]
      omega
    exact (plain u P).trans_lt ((P.bound _ _).trans_le (level_win P F e w.1))
  apply gainA.not_ge
  apply d.po Y y _ a
  intro i
  by_cases l : i = a
  · subst i; exact gainA.le
  by_cases v : i = b
  · subst i
    have out : b ∉ winners F b X := fun h ↦ h.1 rfl
    have g : B ⊆ base (Y b) := rb.symm.subset.trans
      (rest b (fun h ↦ h.elim l out))
    rcases pay with q|q
    · exact d.preserve b (by rw [len]; simpa [n,l] using q) (fun h ↦ False.elim (out h))
        (fun _ ↦ baseB.trans g)
    apply le_of_lt
    apply gain
    exact (plain out P).trans_lt (((P.mono _) (q.trans_subset g)).trans_le
      (level_base _ _ _ _ _))
  apply d.preserve i (by rw [len]; simp [n,l,v]) (fun h ↦ (win i (.inr h)).1)
  intro h
  have q : i ∉ U := fun w ↦ w.elim l h
  exact (away q v).symm.subset.trans (rest i q)

end Trial
end FairMany.Clone
