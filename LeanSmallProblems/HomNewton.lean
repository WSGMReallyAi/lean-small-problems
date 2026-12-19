module
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-! Newton's recursion in power sums, evaluated on the left side of
a complete bipartite pattern. See hom-rays.md for grouping by partitions. -/
noncomputable section
@[expose] public section
namespace HomNewton
open Finset MvPolynomial
variable {K : Type*} [Field K]

def pairs (k : ℕ) := (antidiagonal k).filter fun a => a.1 < k

/-- The elementary polynomial written recursively in formal power sums. -/
def elementary (p : ℕ → K) (k : ℕ) : K :=
  if k = 0 then 1 else
    (-1) ^ (k + 1) * (∑ a ∈ (pairs k).attach,
      (-1) ^ a.val.1 * elementary p a.val.1 * p a.val.2) / (k : K)
termination_by k
decreasing_by exact (mem_filter.mp a.property).2

def powers {n : ℕ} (y : Fin n → K) (j : ℕ) := ∑ i, y i ^ j

variable [CharZero K] {n r : ℕ}

theorem newton (y : Fin n → K) (k : ℕ) :
    elementary (powers y) k = eval y (esymm (Fin n) K k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [elementary]
    split
    · rename_i hz
      simp [hz]
    · rename_i nz
      rw [div_eq_iff (Nat.cast_ne_zero.mpr nz),mul_comm (eval y _)]
      have h := congrArg (eval y) (mul_esymm_eq_sum (Fin n) K k)
      simp only [map_mul,map_natCast,map_pow,map_neg,map_one,eval_sum,psum,eval_X] at h
      rw [h, ← sum_attach ((antidiagonal k).filter fun a => a.1 < k)]
      congr 1
      refine sum_congr rfl fun a _ => ?_
      rw [ih _ (mem_filter.mp a.property).2]
      rfl

/-- The terms of the power sum recurrence that split k into at least two parts. -/
def rest (p : ℕ → K) (k : ℕ) :=
  -∑ a ∈ antidiagonal k with a.1 ∈ Set.Ioo 0 k,
    (-1) ^ a.1 * elementary p a.1 * p a.2

theorem obstruct (y : Fin n → K) :
    rest (powers y) (n + 1) = powers y (n + 1) := by
  have h := congrArg (eval y) (psum_eq_mul_esymm_sub_sum (Fin n) K (n + 1) (by omega))
  have z : esymm (Fin n) K (n + 1) = 0 := by
    rw [esymm,powersetCard_eq_empty.mpr (by simp),sum_empty]
  simp only [z,mul_zero,zero_sub,map_neg,eval_sum,map_mul,map_pow,map_one,psum,eval_X] at h
  simpa only [rest,powers,newton] using h.symm

/-- The whole high-dimensional expression equals the single-row star. -/
theorem star (x : Fin n → Fin n → K) (r : ℕ) :
    ∑ g : Fin r → Fin n, rest (powers fun i => ∏ b, x i (g b)) (n + 1) =
      ∑ i, (∑ j, x i j ^ (n + 1)) ^ r := by
  simp only [obstruct,powers,← prod_pow]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simpa using (Fintype.prod_sum (κ := fun _ : Fin r => Fin n)
    (fun _ j => x i j ^ (n + 1))).symm

end HomNewton
