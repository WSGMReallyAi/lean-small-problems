module

public import LeanSmallProblems.FairJointRaise

/-! A uniform bound for any number of failed common deletion tests. -/
@[expose] public section
namespace FairMany.Atlas.Joint
open Set Deletion
variable {I G R T : Type*} [LinearOrder R] {u : I → Set G → R}
  [Finite I] [Finite G] {k q : ℕ}

lemma pair_size {X : I → Set G} (x : Feasible X) (l : live X = univ)
    (size : Nat.card G = Nat.card I + q) {i j : I} (n : i ≠ j) :
    (X i).ncard + (X j).ncard ≤ q + 2 := by
  classical
  have a := spent (J := {i,j}) x
  have e : (⋃ z, if z ∈ ({i,j} : Set I) then X z else ∅) = X i ∪ X j := by
    ext g
    simp only [mem_iUnion,mem_ite_empty_right,mem_insert_iff,mem_singleton_iff,mem_union]
    grind
  have d : Disjoint (X i) (X j) := disjoint_left.mpr fun _ r s ↦ n (x r s)
  rw [used,e,ncard_union_eq d,l,ncard_sdiff (subset_univ _),ncard_univ,ncard_pair n] at a
  omega

/-- The numeric condition uses the largest possible remainder q+1-k.
The pivot consumes at most the complementary number of items plus one. -/
lemma balance {r d b : ℕ} (rr : 3 ≤ r) (pos : 0 < b)
    (joint : k + d + b ≤ q + 2) (h : (r - 2) * (q + 1 - k) ≤ k) :
    (r - 2) * d + b ≤ k + 1 ∧ (r - 1) * d + b ≤ q + 2 := by
  have v := Nat.mul_le_mul_left (r - 2) (show d + (b - 1) ≤ q + 1 - k by omega)
  rw [Nat.mul_add] at v
  have z : b - 1 ≤ (r - 2) * (b - 1) := Nat.le_mul_of_pos_left _ (by omega)
  rw [show r - 1 = r - 2 + 1 by omega,Nat.add_mul,Nat.one_mul]
  omega

variable [Fintype T]

theorem many (m : ∀ i, StrictMono (u i)) (n : 3 ≤ Nat.card I)
    (size : Nat.card G = Nat.card I + q) (r : 3 ≤ Fintype.card T)
    (h : (Fintype.card T - 2) * (q + 1 - k) ≤ k)
    (X : T → I → Set G) (x : ∀ t, Feasible (X t)) (l : ∀ t, live (X t) = univ)
    (j : T → I) (O : T → Set I) (fail : ∀ t, ¬ Pass u (X t) (j t) (O t) k) :
    raised univ O u (fun t i ↦ u i (X t i)) := by
  classical
  let A t := X t (j t)
  let d t := (A t).ncard - k
  have large (t) : k < (A t).ncard := by
    by_contra! z
    exact fail t ⟨_,Subset.rfl,z,fun i _ ↦ (m i).monotone (by simp)⟩
  have sz (t) : (A t).ncard = k + d t := (Nat.add_sub_of_le (large t).le).symm
  have out (t) : ∃ i ∈ O t, i ≠ j t := by
    by_contra! z
    exact fail t ⟨∅,empty_subset _,by simp,fun i a ↦ by rw [z i a]; simp⟩
  choose i mem ne using out
  let B t := X t (i t)
  have non (t) : (B t).Nonempty := show i t ∈ live (X t) by rw [l]; trivial
  have apart (t) : Disjoint (B t) (A t) := disjoint_left.mpr fun _ a b ↦ ne t (x t a b)
  have num (t) := balance (d := d t) r ((ncard_pos (toFinite _)).mpr (non t))
    (by rw [← sz]; exact pair_size (x t) (l t) size (ne t).symm) h
  refine pack m n size r sz (fun t ↦ Nat.sub_pos_of_lt (large t)) non apart
    (fun t ↦ (num t).1) (fun t ↦ (num t).2) (fun t ↦ ⟨i t,mem t,rfl⟩) ?_
  intro t W a b
  by_contra! bad
  apply fail t
  refine ⟨A t \ W,sdiff_subset,?_,fun z p ↦ ?_⟩
  · rw [ncard_sdiff a,b,sz]
    omega
  exact ((m z).monotone (show A t \ (A t \ W) ⊆ W by grind)).trans (bad z p)

end FairMany.Atlas.Joint
