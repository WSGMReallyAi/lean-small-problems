module
public import LeanSmallProblems.HomPolynomials.Parity
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith

/-! # Linear recovery from incidence counts and invertible colour blocks
See notes/hom-pivots.md for the combinatorial reduction. -/

@[expose] public section
noncomputable section
namespace HomPivot
open Finset Matrix
variable {I J U : Type*} [Fintype I] [DecidableEq I]

/-- Nonzero determinant survives one representative from each row class. -/
theorem chooseRows (s : I → Finset U) (v : U → I → ℚ)
    (nz : (Matrix.of fun i j => ∑ u ∈ s i, v u j).det ≠ 0) :
    ∃ f : I → U, (∀ i, f i ∈ s i) ∧ (Matrix.of fun i => v (f i)).det ≠ 0 := by
  classical
  have h := (Matrix.detRowAlternating (n := I) (R := ℚ)).toMultilinearMap.map_sum_finset
    (fun _ u => v u) s
  have he : (Matrix.of fun i j => ∑ u ∈ s i, v u j).det =
      ∑ f ∈ Fintype.piFinset s, (Matrix.of fun i => v (f i)).det := by
    have e : (fun i j => ∑ u ∈ s i, v u j) = (fun i => ∑ u ∈ s i, v u) := by
      ext; simp
    rw [e]
    exact h
  rw [he] at nz
  obtain ⟨f,hf,hn⟩ := exists_ne_zero_of_sum_ne_zero nz
  exact ⟨f,Fintype.mem_piFinset.mp hf,hn⟩

/-- A nonsingular aggregated block contains a transversal nonsingular minor. -/
theorem transversal (A : Matrix U J ℚ) (s : I → Finset U) (t : I → Finset J)
    (nz : (Matrix.of fun i j => ∑ u ∈ s i, ∑ v ∈ t j, A u v).det ≠ 0) :
    ∃ f : I → U, ∃ g : I → J, (∀ i, f i ∈ s i) ∧ (∀ i, g i ∈ t i) ∧
      (A.submatrix f g).det ≠ 0 := by
  obtain ⟨f,hf,e⟩ := chooseRows s (fun u j => ∑ v ∈ t j, A u v) nz
  rw [← det_transpose] at e
  obtain ⟨g,hg,u⟩ := chooseRows t (fun v i => A (f i) v) e
  exact ⟨f,g,hf,hg,by rw [← det_transpose]; exact u⟩

omit [DecidableEq I] in
/-- Positive masses and an extremal transversal force singleton classes. -/
theorem single (s : I → Finset U) (f : I → U) (w : U → ℕ)
    (pos : ∀ x, 0 < w x) (mem : ∀ i, f i ∈ s i)
    (minimal : (∑ i, ∑ u ∈ s i, w u) ≤ ∑ i, w (f i)) (i : I) :
    s i = {f i} := by
  classical
  have h := (sum_eq_sum_iff_of_le (s := univ)
    (f := fun j => w (f j)) (g := fun j => ∑ u ∈ s j, w u)
    (fun j _ => single_le_sum (fun u _ => Nat.zero_le (w u)) (mem j))).mp
      (le_antisymm (sum_le_sum fun j _ => single_le_sum
        (fun u _ => Nat.zero_le (w u)) (mem j)) minimal) i (mem_univ i)
  refine eq_singleton_iff_unique_mem.mpr ⟨mem i,?_⟩
  intro x hx
  by_contra ne
  have b := sum_le_sum_of_subset (f := w)
    (show ({x, f i} : Finset U) ⊆ s i from insert_subset hx (singleton_subset_iff.mpr (mem i)))
  rw [sum_insert (by simp [ne]),sum_singleton] at b
  have := pos x
  omega

/-- Each remaining entry is determined by its two strips and the pivot. -/
theorem recover (P : Matrix I I ℚ) (B : Matrix I Unit ℚ)
    (C : Matrix Unit I ℚ) (D : Matrix Unit Unit ℚ)
    (hp : P.det ≠ 0) (bound : (fromBlocks P B C D).rank ≤ Fintype.card I) :
    D = C * P⁻¹ * B := by
  let := P.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hp)
  have h : (fromBlocks P B C D).det = 0 := by
    by_contra hn
    rw [rank_of_det_ne_zero hn,Fintype.card_sum,Fintype.card_unit] at bound
    omega
  rw [det_fromBlocks₁₁,invOf_eq_nonsing_inv,det_unique (D - C * P⁻¹ * B)] at h
  have e := (mul_eq_zero.mp h).resolve_left hp
  exact Matrix.ext fun i j => sub_eq_zero.mp e

theorem entry [Finite J] (A : Matrix U J ℚ) (f : I → U) (g : I → J)
    (hp : (A.submatrix f g).det ≠ 0) (small : A.rank ≤ Fintype.card I) (x : U) (y : J) :
    A x y = ((A.submatrix (fun _ : Unit => x) g) * (A.submatrix f g)⁻¹ *
      (A.submatrix f (fun _ : Unit => y))) () () := by
  let r := Sum.elim f (fun _ : Unit => x)
  let c := Sum.elim g (fun _ : Unit => y)
  have he : A.submatrix r c = fromBlocks (A.submatrix f g)
      (A.submatrix f (fun _ : Unit => y)) (A.submatrix (fun _ : Unit => x) g)
      (A.submatrix (fun _ : Unit => x) (fun _ : Unit => y)) := by
    ext i j; cases i <;> cases j <;> rfl
  have h := (rank_submatrix_le A r c).trans small
  rw [he] at h
  exact congrArg (fun M : Matrix Unit Unit ℚ => M () ()) (recover _ _ _ _ hp h)

end HomPivot
