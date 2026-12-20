module

public import LeanSmallProblems.FairAtlasProject
public import LeanSmallProblems.FairDemandMasks

/-! Mandatory utility vectors and demand values on a Pareto frontier. -/
@[expose] public section
namespace FairMany.Atlas
open Set Deletion
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R} {S : Set I}
  {X : I → Set G} {i j : I} [Finite I] [Finite G]

def Best (u : I → Set G → R) (S : Set I) (i : I) (X : I → Set G) :=
  ∀ B, B.ncard + (S.ncard - 1) ≤ Nat.card G → u i B ≤ u i (X i)

theorem peak_size (m : ∀ i, StrictMono (u i)) (x : Feasible X) (l : live X = S)
    (b : i ∈ S) (h : Best u S i X) :
    (X i).ncard + (S.ncard - 1) = Nat.card G := by
  subst S
  refine le_antisymm (capacity x b) (le_of_not_gt fun t ↦ ?_)
  have e : ¬ (univ : Set G) ⊆ X i := by
    intro a
    have := ncard_le_ncard a
    rw [ncard_univ] at this
    omega
  obtain ⟨g,_,a⟩ := not_subset.mp e
  exact (m i (ssubset_insert a)).not_ge (h _ (by rw [ncard_insert_of_notMem a]; omega))

theorem rest_size (m : ∀ i, StrictMono (u i)) (x : Feasible X) (l : live X = S)
    (b : i ∈ S) (h : Best u S i X) (t : j ∈ S) (n : j ≠ i) : (X j).ncard = 1 := by
  classical
  subst S
  have p := peak_size m x rfl b h
  have a := spent (J := {j,i}) x
  have e : (⋃ k, if k ∈ ({j,i} : Set I) then X k else ∅) = X j ∪ X i := by
    ext g
    simp only [mem_iUnion,mem_ite_empty_right,mem_insert_iff,mem_singleton_iff,mem_union]
    grind
  have d : Disjoint (X j) (X i) := disjoint_left.mpr fun _ r s ↦ n (x r s)
  rw [used,e,ncard_union_eq d,ncard_sdiff (show ({j,i} : Set I) ⊆ live X by
    exact insert_subset t (singleton_subset_iff.mpr b)),ncard_pair n] at a
  have := (ncard_pos (toFinite _)).mpr t
  omega

theorem mandatory (m : ∀ i, StrictMono (u i)) (b : i ∈ S) (a : S.ncard ≤ Nat.card G)
    {o : I} (e : o ∉ S) :
    ∃ X p, Partitioned X ∧ Efficient u X ∧ live X = S ∧ Best u S i X ∧ Records p u X ∧
      ∀ T : Set I, o ∈ T → p i T + (S.ncard - 1) = Nat.card G ∧
        (∀ j ∈ S, j ≠ i → p j T = 1) ∧ ∀ j ∉ S, p j T = 0 := by
  obtain ⟨Y,y,f,l,q⟩ := peak m b a
  obtain ⟨p,r,_⟩ := record m Y
  obtain ⟨K,k⟩ := r.fits m
  refine ⟨Y,p,y,f,l,q,r,fun T w ↦ ?_⟩
  have eq (j) : p j T = (Y j).ncard := by
    rw [← k.size,Subset.antisymm (k.sub j T) (k.empty o (absent Y (l ▸ e)) j T w)]
  rw [eq]
  exact ⟨peak_size m y.1 l b q,fun j t n ↦ (eq j).trans (rest_size m y.1 l b q t n),
    fun j t ↦ by rw [eq,absent Y (show j ∉ live Y by rwa [l]),ncard_empty]⟩

end FairMany.Atlas
