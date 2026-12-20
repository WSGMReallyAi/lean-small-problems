module

public import LeanSmallProblems.FairJointTwo

/-! A pair of failed checks can be met for up to 2a+2b+1 extra items,
even for different groups, origins, targets, and budgets. -/
@[expose] public section
namespace FairMany.Atlas.Joint
open Set Deletion
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  [Finite I] [Finite G] {q : ℕ}

theorem double (m : ∀ i, StrictMono (u i)) (n : 2 ≤ Nat.card I)
    (size : Nat.card G = Nat.card I + q) (k : Bool → ℕ) (hk : ∀ t, 0 < k t)
    (cap : q ≤ 2 * k true + 2 * k false + 1)
    (X : Bool → I → Set G) (x : ∀ t, Feasible (X t)) (l : ∀ t, live (X t) = univ)
    (j : Bool → I) (O : Bool → Set I) (fail : ∀ t, ¬ Pass u (X t) (j t) (O t) (k t)) :
    raised univ O u (fun t i ↦ u i (X t i)) := by
  classical
  have : Nonempty I := (Nat.card_pos_iff.mp (show 0 < Nat.card I by omega)).1
  let A t := X t (j t)
  let d t := (A t).ncard - k t
  have large (t) : k t < (A t).ncard := by
    by_contra! z
    exact fail t ⟨_,Subset.rfl,z,fun i _ ↦ (m i).monotone (by simp)⟩
  have sz (t) : (A t).ncard = k t + d t := (Nat.add_sub_of_le (large t).le).symm
  have out (t) : ∃ i ∈ O t, i ≠ j t := by
    by_contra! z
    exact fail t ⟨∅,empty_subset _,by simp,fun i a ↦ by rw [z i a]; simp⟩
  choose i mem ne using out
  let B t := X t (i t)
  have sep (t) : Disjoint (A t) (B t) := disjoint_left.mpr fun _ a b ↦ (ne t) (x t b a)
  have c (t) : (A t).ncard + (B t).ncard ≤ q + 2 := pair_size (x t) (l t) size (ne t).symm
  obtain ⟨W,Z,w,z,p,b⟩ := two_sets (by omega) cap (sz true) (sz false) (c true) (c false)
    (sep true) (sep false) (hk true) (hk false)
  let H (t : Bool) := if t then W else Z
  have f : Feasible H := by
    intro s t _ a h
    cases s <;> cases t
    · rfl
    · exact False.elim (disjoint_left.mp p h a)
    · exact False.elim (disjoint_left.mp p a h)
    · rfl
  have a (t) : offer (A t) (B t) (d t) (H t) := by cases t <;> assumption
  have y (t) : (H t).ncard = (H t).ncard - 1 + 1 := by
    rcases a t with ⟨_,e⟩|s
    · have p : 0 < d t := Nat.sub_pos_of_lt (large t)
      omega
    have := ncard_lt_ncard s
    omega
  refine coalesce m univ_nonempty (fun _ ↦ subset_univ _) (c := fun t ↦ (H t).ncard - 1)
    ?_ f y ?_
  · have e : (W.ncard = W.ncard - 1 + 1) := y true
    have g : (Z.ncard = Z.ncard - 1 + 1) := y false
    rw [Fintype.sum_bool,ncard_univ]
    change W.ncard - 1 + (Z.ncard - 1) + Nat.card I ≤ Nat.card G
    omega
  intro t
  rcases a t with ⟨s,e⟩|h
  · by_contra! bad
    apply fail t
    refine ⟨A t \ H t,sdiff_subset,?_,fun l p ↦ ?_⟩
    · rw [ncard_sdiff s,e,sz]
      omega
    exact ((m l).monotone (show A t \ (A t \ H t) ⊆ H t by grind)).trans (bad l p)
  exact ⟨i t,mem t,m _ h⟩

end FairMany.Atlas.Joint
