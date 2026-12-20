module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! # Cut matrices and reconstruction from local data

See notes/hom-cut-rank.md. The matrix and finite certificate lemmas do
not assume the combinatorial or polynomial implementation. -/

@[expose] public section
namespace HomCutRank
open Matrix Finset

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

omit [Fintype I] [Fintype J] in
theorem minor [Finite J] (A : Matrix I J ℚ) [DecidableEq K] (p : K → I) (q : K → J)
    (h : (A.submatrix p q).det ≠ 0) : Fintype.card K ≤ A.rank :=
  (rank_of_det_ne_zero h) ▸ A.rank_submatrix_le p q

omit [Fintype I] [Fintype J] in
theorem rectangles [Finite J] (A : Matrix I J ℚ) (h : A.rank ≤ 1) (i u : I) (j v : J) :
    A i j * A u v = A i v * A u j := by
  let p : Fin 2 → I := ![i,u]
  let q : Fin 2 → J := ![j,v]
  have z : (A.submatrix p q).det = 0 := by
    by_contra b
    have e := (minor A p q b).trans h
    simp at e
  rw [det_fin_two, sub_eq_zero] at z
  exact z

def total (A : Matrix I J ℚ) : ℚ := ∑ i, ∑ j, A i j
def rows (A : Matrix I J ℚ) (i : I) : ℚ := ∑ j, A i j
def cols (A : Matrix I J ℚ) (j : J) : ℚ := ∑ i, A i j

theorem marginal (A : Matrix I J ℚ) (h : A.rank ≤ 1) (i : I) (j : J) :
    A i j * total A = rows A i * cols A j := by
  unfold total rows cols
  rw [mul_sum, mul_comm (∑ _ : J, _), sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun v _ => (rectangles A h i u j v).trans (mul_comm _ _)

theorem recover_iff (A : Matrix I J ℚ) (h : total A ≠ 0) :
    A.rank ≤ 1 ↔ ∀ i j, A i j = rows A i * cols A j / total A := by
  constructor
  · exact fun r i j => (eq_div_iff h).mpr (marginal A r i j)
  · intro r
    have e : A = vecMulVec (rows A) (fun j => cols A j / total A) := by
      ext i j
      exact (r i j).trans (mul_div_assoc _ _ _)
    exact e.symm ▸ rank_vecMulVec_le (rows A) (fun j => cols A j / total A)

theorem noLoss (A B : Matrix I J ℚ) (h : total A ≠ 0)
    (a : A.rank ≤ 1) (b : B.rank ≤ 1) (hr : rows A = rows B) (hc : cols A = cols B) :
    A = B := by
  have ht : total A = total B := congrArg (fun r : I → ℚ => ∑ i, r i) hr
  ext i j
  rw [(recover_iff A h).mp a, (recover_iff B (ht ▸ h)).mp b, hr,hc,ht]

/-- Two different labeled matchings with identical marginals. -/
theorem lost :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℚ, rows A = rows B ∧ cols A = cols B ∧
      A.rank = 2 ∧ B.rank = 2 ∧ A ≠ B := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := !![1,0;0,1]
  let B : Matrix (Fin 2) (Fin 2) ℚ := !![0,1;1,0]
  refine ⟨A,B,?_,?_,?_,?_,?_⟩
  · funext i
    simp [rows,A,B,Fin.sum_univ_two,add_comm]
  · funext j
    simp [cols,A,B,Fin.sum_univ_two,add_comm]
  · simpa using rank_of_det_ne_zero (A := A) (by simp [A, det_fin_two])
  · simpa using rank_of_det_ne_zero (A := B) (by simp [B, det_fin_two])
  · intro h
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 0) h
    simp [A,B] at this

omit [Fintype I] [Fintype J] in
theorem factorRank [Finite J] (U : Matrix I K ℚ) (V : Matrix K J ℚ) :
    (U * V).rank ≤ Fintype.card K :=
  (rank_mul_le_left U V).trans (rank_le_card_width U)

theorem gramSum (U : Matrix I K ℤ) (V : Matrix K J ℤ) :
    (∑ i, ∑ j, ((U * V) i j)^2) =
    ∑ k, ∑ l, (Uᵀ * U) k l * (V * Vᵀ) k l := by
  have step (i : I) (j : J) :
      ((U * V) i j)^2 = ∑ k, ∑ l, U i k * U i l * (V k j * V l j) := by
    rw [pow_two, Matrix.mul_apply, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by ring
  simp_rw [step]
  conv_lhs =>
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp_rw [Matrix.mul_apply,transpose_apply, sum_mul]
  conv_lhs =>
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => (mul_sum ..).symm

def score (A : Matrix I J ℤ) (U : Matrix I K ℤ) (V : Matrix K J ℤ) : ℤ :=
  2 * (∑ i, ∑ j, A i j * (U * V) i j) -
    ∑ k, ∑ l, (Uᵀ * U) k l * (V * Vᵀ) k l

theorem residual (A : Matrix I J ℤ) (U : Matrix I K ℤ) (V : Matrix K J ℤ) :
    (∑ i, ∑ j, (A i j)^2) - score A U V =
    ∑ i, ∑ j, (A i j - (U*V) i j)^2 := by
  unfold score
  rw [← gramSum]
  simp only [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem exactScore (A : Matrix I J ℤ) (U : Matrix I K ℤ) (V : Matrix K J ℤ) :
    score A U V ≤ ∑ i, ∑ j, (A i j)^2 ∧
    (score A U V = ∑ i, ∑ j, (A i j)^2 ↔ U * V = A) := by
  have l (i : I) (j : J) := sq_nonneg (A i j - (U*V) i j)
  have m (i : I) := sum_nonneg (s := univ) (fun j _ => l i j)
  constructor
  · rw [← sub_nonneg, residual]
    exact sum_nonneg fun i _ => m i
  · rw [eq_comm, ← sub_eq_zero,residual, sum_eq_zero_iff_of_nonneg (fun i _ => m i)]
    simp only [mem_univ,forall_const,sum_eq_zero_iff_of_nonneg (fun j _ => l _ j),
      sq_eq_zero_iff,sub_eq_zero]
    exact ⟨fun h => Matrix.ext fun i j => (h i j).symm,
      fun h i j => congrArg (fun B => B i j) h.symm⟩

variable [DecidableEq K]

theorem gramDet (U : Matrix I K ℤ) (T : Matrix K K ℤ) :
    ((U*T)ᵀ * (U*T)).det = (Uᵀ * U).det * T.det^2 := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ,
      det_mul,det_mul,det_transpose]
  ring

/-- If the actual column lattice has basis U*T and the proposed
integer span has basis U, equality of volumes forces a basis change. -/
theorem primitive (U : Matrix I K ℤ) (T : Matrix K K ℤ)
    (hp : 0 < (Uᵀ * U).det) (ht : T.det ≠ 0) :
    (Uᵀ * U).det ≤ ((U*T)ᵀ * (U*T)).det ∧
    ((Uᵀ * U).det = ((U*T)ᵀ * (U*T)).det ↔ IsUnit T) := by
  rw [gramDet, isUnit_iff_isUnit_det, Int.isUnit_iff]
  have h : 1 ≤ T.det^2 := by
    rcases lt_or_gt_of_ne ht with h|h
    · have : T.det ≤ -1 := by omega
      nlinarith
    · have : T.det ≥ 1 := by omega
      nlinarith
  refine ⟨by nlinarith,?_⟩
  constructor
  · intro e
    have he : T.det^2 = 1 := mul_left_cancel₀ hp.ne' (by rw [mul_one]; exact e.symm)
    have z : (T.det-1)*(T.det+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp z with l|l <;> omega
  · rintro (h₁|h₁) <;> simp [h₁]

omit [Fintype I] [Fintype J] in
theorem changeBasis (U : Matrix I K ℤ) (V : Matrix K J ℤ)
    (T W : Matrix K K ℤ) (h : T * W = 1) :
    U * T * (W * V) = U * V := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc T,h,Matrix.one_mul]

section Shortest
variable {A : Type*} [AddCommGroup A]

/-- If v and w are shortest nonzero vectors in the same residue class
modulo three, write their difference as 3z. The triangle bound would
force 3 times the minimum length to be at most twice that minimum. -/
theorem shortest {F : Type*} (x : F → A) (length : A → ℝ)
    (tri : ∀ v w, length (v - w) ≤ length v + length w)
    (triple : ∀ z, length (3 • z) = 3 * length z)
    (l : ℝ) (pos : 0 < l) (low : ∀ z, z ≠ 0 → l ≤ length z)
    (short : ∀ i, length (x i) = l)
    (u v : F) (e : ∃ z, x u - x v = 3 • z) : x u = x v := by
  obtain ⟨z,h⟩ := e
  by_cases hz : z = 0
  · simpa [hz,sub_eq_zero] using h
  have a := tri (x u) (x v)
  rw [short,short,h,triple] at a
  linarith [low z hz]

theorem residueCount {F : Type*} [Fintype F] (x : F → A) (inj : Function.Injective x)
    (length : A → ℝ) (tri : ∀ v w, length (v - w) ≤ length v + length w)
    (triple : ∀ z, length (3 • z) = 3 * length z)
    (l : ℝ) (pos : 0 < l) (low : ∀ z, z ≠ 0 → l ≤ length z)
    (short : ∀ i, length (x i) = l)
    {r : ℕ} (tag : F → Fin r → Fin 3)
    (same : ∀ i j, tag i = tag j → ∃ z, x i - x j = 3 • z) :
    Fintype.card F ≤ 3^r := by
  have hi : Function.Injective tag := fun i j h =>
    inj (shortest x length tri triple l pos low short i j (same i j h))
  simpa using Fintype.card_le_of_injective tag hi

end Shortest

/-- A common total forces every local lower bound to be sharp. -/
theorem joint {B : Type*} (s : Finset B) (cost bound : B → ℤ)
    (h : ∀ i ∈ s, cost i ≤ bound i)
    (sum : ∑ i ∈ s, cost i = ∑ i ∈ s, bound i) :
    ∀ i ∈ s, cost i = bound i := (sum_eq_sum_iff_of_le h).mp sum

theorem budget {B : Type*} (s : Finset B) (r : B → ℕ)
    (h : ∀ i ∈ s, 2 ≤ r i) :
    s.card ≤ ∑ i ∈ s, (r i - 1) ∧
    ∑ i ∈ s, r i ≤ 2 * ∑ i ∈ s, (r i - 1) := by
  constructor
  · simpa using sum_le_sum (s := s) (f := fun _ => 1)
      (g := fun i => r i - 1) (fun i hi => by have := h i hi; omega)
  · rw [mul_sum]
    exact sum_le_sum fun i hi => by have := h i hi; omega

/-- A signature from two-step counts in the equal-degree matching example.
The common terms (including the diagonal) are absorbed into C. -/
theorem distinctSignature {B : Type*} [Fintype B] [DecidableEq B] (v : B → ℤ)
    (inj : Function.Injective v) (C : ℤ) (large : 2 < Fintype.card B) :
    Function.Injective (fun i => C + ∑ j ∈ univ.erase i, (v i + v j)) := by
  classical
  have step (i : B) :
      C + ∑ j ∈ univ.erase i, (v i + v j) =
      C + ((Fintype.card B : ℤ)-2)*v i + ∑ j, v j := by
    have a := sum_erase_add (s := univ) (fun j => v i + v j) (mem_univ i)
    conv_rhs at a => rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    linarith
  intro i j h
  dsimp at h
  rw [step,step,add_left_inj,add_right_inj] at h
  exact inj (mul_left_cancel₀ (by omega : (Fintype.card B : ℤ)-2 ≠ 0) h)

end HomCutRank
