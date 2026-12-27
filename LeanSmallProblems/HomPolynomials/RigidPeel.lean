module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Ambiguity in decomposing a matrix as a low rank part and a sparse part

The rows on which a matrix is nonzero are covered by the supports of any
column basis. This controls both sets of exceptional indices in a pair of
decompositions, with separate sparsity budgets for rows and columns.
-/

@[expose] public section
noncomputable section
namespace HomRigid
open Finset Matrix Submodule

variable {I J K : Type*} [Field K] {d k : ℕ}

open Classical in
/-- A matrix with at most d nonzero entries in each column. -/
def ColSparse [Fintype I] (A : Matrix I J K) (d : ℕ) : Prop :=
  ∀ j, #{i | A i j ≠ 0} ≤ d

open Classical in
/-- Indices of rows having at least one nonzero entry. -/
def activeRows [Fintype I] (A : Matrix I J K) : Finset I :=
  univ.filter fun i => ∃ j, A i j ≠ 0

variable [Fintype I]

/-- A column basis covers all nonzero rows. The set of column indices can be infinite. -/
theorem nonzero_rows (A : Matrix I J K) (h : ColSparse A d) :
    (activeRows A).card ≤ d * A.rank := by
  classical
  obtain ⟨B,sub,size,spans,_⟩ :=
    exists_finset_span_eq_linearIndepOn K (Set.range A.col)
  let S (v : I → K) := univ.filter fun i => v i ≠ 0
  have cover : activeRows A ⊆ B.biUnion S := by
    intro i hi
    obtain ⟨j,ne⟩ := (mem_filter.mp hi).2
    by_contra outside
    let p : (I → K) →ₗ[K] K := LinearMap.proj i
    have van : span K (Set.range A.col) ≤ LinearMap.ker p := by
      rw [← spans]
      apply span_le.mpr
      intro v hv
      change v i = 0
      by_contra nz
      exact outside (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_univ _,nz⟩⟩)
    exact ne (van (subset_span (Set.mem_range_self j)))
  calc
    _ ≤ #(B.biUnion S) := card_le_card cover
    _ ≤ ∑ v ∈ B, #(S v) := card_biUnion_le
    _ ≤ ∑ _v ∈ B, d := by
      apply sum_le_sum
      intro v hv
      obtain ⟨j,rfl⟩ := sub hv
      exact h j
    _ = d * A.rank := by rw [sum_const, smul_eq_mul, size, finrank_span_range_col, mul_comm]

omit [Fintype I] in
/-- Rank subadditivity for a difference of rectangular matrices. -/
theorem rank_difference [Finite I] (A B : Matrix I J K) :
    (A - B).rank ≤ A.rank + B.rank := by
  let U := span K (Set.range A.col)
  let W := span K (Set.range B.col)
  have inc : span K (Set.range (A - B).col) ≤ U ⊔ W := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    change A.col j - B.col j ∈ U ⊔ W
    exact sub_mem (mem_sup_left (subset_span (Set.mem_range_self j)))
      (mem_sup_right (subset_span (Set.mem_range_self j)))
  exact (finrank_mono inc).trans (finrank_add_le_finrank_add_finrank U W)

/-- Column sparsity budgets add under subtraction. -/
theorem ColSparse.sub {A B : Matrix I J K} (h : ColSparse A d) (g : ColSparse B k) :
    ColSparse (A - B) (d + k) := by
  classical
  intro j
  apply le_trans _ (Nat.add_le_add (h j) (g j))
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  simp only [mem_union, mem_filter, mem_univ, true_and]
  by_contra! both
  exact (mem_filter.mp hi).2 (sub_eq_zero.mpr (both.1.trans both.2.symm))

/-- Row membership records a genuine discrepancy of the two parts. -/
theorem mem_difference {A B : Matrix I J K} {i : I} :
    i ∈ activeRows (A - B) ↔ ∃ j, A i j ≠ B i j := by
  classical
  rw [activeRows, mem_filter, and_iff_right (mem_univ _)]
  exact exists_congr fun j => not_congr (show (A - B) i j = 0 ↔ A i j = B i j from sub_eq_zero)

/-- Nonzero rows and columns of a sparse matrix of rank at most k. -/
theorem supports [Fintype J] (A : Matrix I J K) {e : ℕ}
    (low : A.rank ≤ k) (col : ColSparse A d) (row : ColSparse Aᵀ e) :
    (activeRows A).card ≤ d * k ∧ (activeRows Aᵀ).card ≤ e * k := by
  exact ⟨(nonzero_rows A col).trans (Nat.mul_le_mul_left d low),
    (nonzero_rows Aᵀ row).trans (Nat.mul_le_mul_left e (by rwa [rank_transpose]))⟩

omit [Fintype I] in
/-- Swapping the two parts of a decomposition changes the sign of the difference. -/
theorem transfer {L F L' F' : Matrix I J K} (eq : L + F = L' + F') :
    L - L' = F' - F := by
  rw [sub_eq_sub_iff_add_eq_add]
  simpa only [add_comm] using eq

/-- All changes between the low rank parts are confined to the Cartesian product of
the exceptional row and column sets. Both budgets can be asymmetric. -/
theorem peel [Fintype J] {L F L' F' : Matrix I J K} {r r' D D' E E' : ℕ}
    (eq : L + F = L' + F')
    (low : L.rank ≤ r) (low' : L'.rank ≤ r')
    (col : ColSparse F D) (col' : ColSparse F' D')
    (row : ColSparse Fᵀ E) (row' : ColSparse F'ᵀ E') :
    (L - L').rank ≤ r + r' ∧
    (activeRows (L - L')).card ≤ (D + D') * (r + r') ∧
    (activeRows (L - L')ᵀ).card ≤ (E + E') * (r + r') := by
  have rank := (rank_difference L L').trans (Nat.add_le_add low low')
  refine ⟨rank, supports (L - L') rank ?_ ?_⟩
  · rw [transfer eq, Nat.add_comm]
    exact col'.sub col
  · rw [transfer eq, transpose_sub, Nat.add_comm]
    exact row'.sub row

end HomRigid
