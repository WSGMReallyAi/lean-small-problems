module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Distinguishing vertices after one round of leaf removal

The univariate power sum prescription (Newton identities over an
algebraically closed field of characteristic zero) is an explicit hypothesis.
One Vandermonde system per total degree gives a joint prescription for
ordinary incidences and pendant incidences with D(D+1) copies per color.
-/

@[expose] public section
namespace HomLeaves
open Finset Matrix
variable {K : Type*} [Field K] [CharZero K]

/-- For each total degree, express arbitrary data in the basis of directions
(1,x) for x = 0,...,D. Only the entries h ≤ d are used later. -/
theorem directions (D : ℕ) (f : ℕ → ℕ → K) :
    ∃ w : ℕ → Fin (D+1) → K, ∀ d h : ℕ, h ≤ D →
      ∑ i : Fin (D+1), w d i * (i.val : K) ^ h = f (d-h) h := by
  let x : Fin (D+1) → K := fun i => i.val
  have inj : Function.Injective x := fun _ _ he => Fin.ext (Nat.cast_injective he)
  have unit : IsUnit (vandermonde x) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr inj))
  have sur := Matrix.vecMul_surjective_iff_isUnit.mpr unit
  choose w hw using fun d : ℕ => sur (fun j => f (d-j.val) j.val)
  refine ⟨w, fun d h hh => ?_⟩
  exact congrFun (hw d) ⟨h, Nat.lt_succ_of_le hh⟩

/-- A vertex with d ordinary edges and h pendant edges has the prescribed
weight f d h after its copies have been summed out. -/
theorem mixed (D : ℕ) (f : ℕ → ℕ → K)
    (powers : ∀ g : ℕ → K, ∃ z : Fin D → K, ∀ k : ℕ, 0 < k → k ≤ D →
      ∑ j, z j ^ k = g k) :
    ∃ a b : Fin (D+1) → Fin D → K, ∀ d h : ℕ, 0 < d+h → d+h ≤ D →
      ∑ i, ∑ j, a i j ^ d * b i j ^ h = f d h := by
  obtain ⟨w, hw⟩ := directions D f
  choose z hz using fun i => powers (fun k => w k i)
  refine ⟨z, fun i j => z i j * i.val, fun d h pos le => ?_⟩
  have e := hw (d+h) h (by omega)
  rw [Nat.add_sub_cancel] at e
  refine Eq.trans ?_ e
  apply sum_congr rfl
  intro i _
  rw [← hz i (d+h) pos le, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_pow, pow_add, mul_assoc]

end HomLeaves
