module

public import LeanSmallProblems.FairAtlasGroups

/-! At most 2k extra items: the only possible exception for two failed
group tests is a common target of size exactly 2k+1. -/
@[expose] public section
namespace FairMany.Atlas
open Set Access Deletion

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  [Finite I] [Finite G] {k : ℕ}

lemma pair_hall {A : Bool → Set G} {d : Bool → ℕ} (size : ∀ b, d b + k = (A b).ncard)
    (small : (A true ∩ A false).ncard ≤ 2 * k) : Hall A d := by
  intro S
  have sub (b) (h : b ∈ S) : A b ⊆ area A S := fun _ x ↦ ⟨b,h,x⟩
  by_cases e : S = Finset.univ
  · subst S
    rw [Fintype.sum_bool]
    have z := ncard_le_ncard (union_subset (sub true (Finset.mem_univ _))
      (sub false (Finset.mem_univ _)))
    have p := ncard_union_add_ncard_inter (A true) (A false)
    have := size true
    have := size false
    omega
  rcases S.eq_empty_or_nonempty with rfl|⟨b,t⟩
  · simp
  have same : S = {b} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨t,fun a h ↦ ?_⟩
    by_contra n
    apply e
    ext l
    have : l = b ∨ l = a := by cases a <;> cases b <;> cases l <;> simp_all
    rcases this with rfl|rfl <;> simp_all
  have z := ncard_le_ncard (sub b t)
  rw [same,Finset.sum_singleton] at *
  have := size b
  omega

theorem pair [Nonempty I] (m : ∀ i, StrictMono (u i)) (size : Nat.card G ≤ Nat.card I + 2 * k)
    (X : Bool → I → Set G) (x : ∀ b, Feasible (X b)) (l : ∀ b, live (X b) = univ)
    (j : Bool → I) (O : Bool → Set I) (fail : ∀ b, ¬ Pass u (X b) (j b) (O b) k) :
    raised univ O u (fun b i ↦ u i (X b i)) ∨
      X true (j true) = X false (j false) ∧ (X true (j true)).ncard = 2 * k + 1 := by
  classical
  let A b := X b (j b)
  have pos : 0 < Nat.card I := Nat.card_pos
  have large (b) : k < (A b).ncard := by
    by_contra! h
    exact fail b ⟨_,Subset.rfl,h,fun i _ ↦ (m i).monotone (by simp)⟩
  have top (b) : (A b).ncard + (Nat.card I - 1) ≤ Nat.card G := by
    have a := capacity (x b) (i := j b) (by rw [l]; trivial)
    rwa [l,ncard_univ] at a
  have y := top true
  have z := top false
  by_cases sm : (A true ∩ A false).ncard ≤ 2 * k
  · left
    let c b := (A b).ncard - (k + 1)
    have r (b) : c b + 1 + k = (A b).ncard := by have := large b; unfold c; omega
    have cap : (∑ b, c b) + (univ : Set I).ncard ≤ Nat.card G := by
      rw [Fintype.sum_bool,ncard_univ]
      have := r true
      have := r false
      omega
    apply group_hall m univ_nonempty (fun _ ↦ subset_univ _) cap (pair_hall r sm)
    intro b B a e
    by_contra! n
    apply fail b
    refine ⟨A b \ B,sdiff_subset,?_,fun i t ↦ ?_⟩
    · rw [ncard_sdiff a,e,← r b]
      omega
    exact ((m i).monotone (show A b \ (A b \ B) ⊆ B by grind)).trans (n i t)
  right
  have h := ncard_le_ncard (inter_subset_left (s := A true) (t := A false))
  have g := ncard_le_ncard (inter_subset_right (s := A true) (t := A false))
  have p := eq_of_subset_of_ncard_le inter_subset_left (show (A true).ncard ≤
    (A true ∩ A false).ncard by omega)
  have q := eq_of_subset_of_ncard_le inter_subset_right (show (A false).ncard ≤
    (A true ∩ A false).ncard by omega)
  exact ⟨p.symm.trans q,show (A true).ncard = 2 * k + 1 by omega⟩

end FairMany.Atlas
