module

public import LeanSmallProblems.FairAtlasPair

/-! Even a common target of maximum size permits both group improvements. -/
@[expose] public section
namespace FairMany.Atlas
open Set Deletion
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  [Finite I] [Finite G] [Nonempty I] {k : ℕ}

/-- Each failed test has a member strictly improved relative to that test's
own starting allocation, in a *single* full-participation PO allocation. -/
theorem both (m : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (size : Nat.card G ≤ Nat.card I + 2 * k)
    (X : Bool → I → Set G) (x : ∀ b, Feasible (X b)) (l : ∀ b, live (X b) = univ)
    (j : Bool → I) (O : Bool → Set I) (fail : ∀ b, ¬ Pass u (X b) (j b) (O b) k) :
    raised univ O u (fun b i ↦ u i (X b i)) := by
  classical
  rcases pair m size X x l j O fail with done | ⟨eq,big⟩
  · exact done
  have pos : 0 < Nat.card I := Nat.card_pos
  let A := X true (j true)
  have cap := capacity (x true) (i := j true) (by rw [l]; trivial)
  rw [l,ncard_univ] at cap
  have e : Nat.card G = Nat.card I + 2 * k := by omega
  have out : ∃ i ∈ O true, i ≠ j true := by
    by_contra! h
    exact fail true ⟨∅,empty_subset _,by simp,fun i t ↦ by rw [h i t]; simp⟩
  obtain ⟨i,a,n⟩ := out
  have best : Best (fun _ : I ↦ @Set.ncard G) univ (j true) (X true) := by
    intro B b
    rw [ncard_univ] at b
    change B.ncard ≤ (X true (j true)).ncard
    omega
  have one := rest_size (fun _ B C t ↦ ncard_lt_ncard t) (x true) (l true)
    (mem_univ _) best (mem_univ i) n
  obtain ⟨D,d,r⟩ := exists_subset_card_eq (s := A) (show k ≤ A.ncard by unfold A; omega)
  obtain ⟨g,t⟩ := (ncard_pos (toFinite _)).mp (r.symm ▸ hk)
  have fresh : g ∉ X true i := fun p ↦ n (x true p (d t))
  have other : ∃ h ∈ O false, u h (X false h) < u h (A \ D) := by
    by_contra! h
    apply fail false
    unfold Pass
    rw [← eq]
    exact ⟨D,d,r.le,h⟩
  let B (b : Bool) := if b then insert g (X true i) else A \ D
  let c (b : Bool) : ℕ := if b then 1 else k
  have sep : Disjoint (B true) (B false) := by
    apply disjoint_left.mpr
    intro z p q
    change z ∈ insert g (X true i) at p
    change z ∈ A \ D at q
    rcases p with rfl|w
    · exact q.2 t
    exact n (x true w q.1)
  have f : Feasible B := by
    intro b b' z p q
    cases b <;> cases b'
    · rfl
    · exact False.elim (disjoint_left.mp sep q p)
    · exact False.elim (disjoint_left.mp sep p q)
    · rfl
  refine coalesce m univ_nonempty (fun _ ↦ subset_univ _) (c := c) ?_ f ?_ ?_
  · simp only [Fintype.sum_bool,c,ncard_univ,ite_true,Bool.false_eq_true,ite_false]
    omega
  · intro b
    cases b
    · change (A \ D).ncard = k + 1
      rw [ncard_sdiff d,r]
      unfold A
      omega
    change (insert g (X true i)).ncard = 1 + 1
    rw [ncard_insert_of_notMem fresh,one]
  intro b
  cases b
  · exact other
  exact ⟨i,a,m i (ssubset_insert fresh)⟩

end FairMany.Atlas
