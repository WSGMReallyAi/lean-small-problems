module
public import LeanSmallProblems.CHSH.DetectorPair
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # The CHSH pair as an explicit finite tensor-product experiment -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Detector

open Matrix

abbrev Qubit := Matrix (Fin 2) (Fin 2) ℝ

def projector (p q : ℝ) (a : Bool) : Qubit :=
  !![(1 + sign a * p) / 2, sign a * q / 2;
      sign a * q / 2, (1 - sign a * p) / 2]

/-- Symmetric projections summing to the identity, on a real qubit. -/
def BinaryPVM (A : Bool → Qubit) : Prop :=
  (∀ a, (A a).IsHermitian ∧ A a * A a = A a) ∧ ∑ a, A a = 1

theorem qubit_eq (A B : Qubit) (h : A 0 0 = B 0 0) (g : A 0 1 = B 0 1)
    (v : A 1 0 = B 1 0) (t : A 1 1 = B 1 1) : A = B := by
  rw [eta_fin_two A, eta_fin_two B, h, g, v, t]

theorem projector_pvm {p q : ℝ} (h : p ^ 2 + q ^ 2 = 1) : BinaryPVM (projector p q) := by
  constructor
  · intro a
    constructor
    · unfold Matrix.IsHermitian
      apply qubit_eq <;> simp [projector]
    · have hsign : (sign a * p) ^ 2 + (sign a * q) ^ 2 = 1 := by
        simp only [mul_pow, sign_sq, one_mul, h]
      apply qubit_eq <;> simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> simp [projector]
        <;> nlinarith
  · rw [Fintype.sum_bool]
    apply qubit_eq <;> simp [projector, sign] <;> ring

def alicePVM (x : Bool) := projector (if x then 0 else 1) (if x then 1 else 0)
def bobPVM (y : Bool) := projector (Real.sqrt 2 / 2) (sign y * (Real.sqrt 2 / 2))

theorem alice_pvm (x : Bool) : BinaryPVM (alicePVM x) := by
  apply projector_pvm
  split <;> norm_num

theorem bob_pvm (y : Bool) : BinaryPVM (bobPVM y) := by
  apply projector_pvm
  rw [mul_pow, sign_sq, one_mul, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Bell vector in the product basis. -/
def epr (z : Fin 2 × Fin 2) : ℝ := if z.1 = z.2 then Real.sqrt 2 / 2 else 0

theorem epr_unit : epr ⬝ᵥ epr = 1 := by
  simp [dotProduct, Fintype.sum_prod_type, epr]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Direct evaluation of the Born rule using a Kronecker product. -/
theorem epr_born (P Q : Qubit) :
    epr ⬝ᵥ ((P.kronecker Q).mulVec epr) =
      (P 0 0 * Q 0 0 + P 0 1 * Q 0 1 + P 1 0 * Q 1 0 + P 1 1 * Q 1 1) / 2 := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, epr]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem pairMass_eq_born (x y a b : Bool) :
    pairMass x y (a, b) =
      epr ⬝ᵥ (((alicePVM x a).kronecker (bobPVM y b)).mulVec epr) := by
  rw [epr_born]
  simp only [pairMass, parity, phase, alicePVM, bobPVM]
  split <;> simp [projector] <;> ring

theorem two_qubit_strategy :
    ∃ (v : Fin 2 × Fin 2 → ℝ) (A B : Bool → Bool → Qubit), v ⬝ᵥ v = 1 ∧
      (∀ x, BinaryPVM (A x)) ∧ (∀ y, BinaryPVM (B y)) ∧
      ∀ x y a b, (pair x y).mass (a, b) = v ⬝ᵥ (((A x a).kronecker (B y b)).mulVec v) := by
  refine ⟨epr, alicePVM, bobPVM, epr_unit, alice_pvm, bob_pvm, ?_⟩
  intro x y a b
  rw [← pairMass_eq_born]
  simp [Prob.mass, pair, Prob.ofWeights]

end CHSH.Detector
