module
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Algebra.Polynomial.BigOperators

/-! # A D-finiteness obstruction from a transcendental Riccati solution

Given a differential field extension, let x' = v(x), deg v = 2.
Every nonconstant polynomial in a transcendental x has linearly independent
successive derivatives over the base. In the mass calculation x = P'/P.
This file does not assume a bound on the order of a potential linear ODE.
-/
@[expose] public section
noncomputable section
namespace RotationImbalanceRiccati
open Polynomial Differential

variable {K : Type*} [Field K] [CharZero K] [Differential K]
variable {E : Type*} [Field E] [Differential E] [Algebra K E] [DifferentialAlgebra K E]

theorem degree_step {v p : K[X]} (hv : v.natDegree = 2) (hp : 0 < p.natDegree) :
    (implicitDeriv v p).natDegree = p.natDegree + 1 := by
  have h₁ : (mapCoeffs p).natDegree ≤ p.natDegree := by
    refine natDegree_le_iff_coeff_eq_zero.mpr ?_
    intro j hj
    rw [coeff_mapCoeffs, coeff_eq_zero_of_natDegree_lt hj, map_zero]
  have hd : derivative p ≠ 0 := by
    intro h
    have he := congrArg (fun f : K[X] => f.coeff (p.natDegree - 1)) h
    simp only [coeff_derivative, coeff_zero, Nat.sub_add_cancel hp] at he
    have hl : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp)
    have hn : ((p.natDegree - 1 : ℕ) : K) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    exact (mul_ne_zero hl hn) he
  have h₂ : (v * derivative p).natDegree = p.natDegree + 1 := by
    rw [natDegree_mul (ne_zero_of_natDegree_gt (by rw [hv]; exact Nat.zero_lt_succ 1)) hd,
      natDegree_derivative, hv]
    omega
  change (mapCoeffs p + v * derivative p).natDegree = _
  rw [natDegree_add_eq_right_of_natDegree_lt (by omega : (mapCoeffs p).natDegree <
    (v * derivative p).natDegree), h₂]

def jet (v p : K[X]) : ℕ → K[X]
  | 0 => p
  | n + 1 => implicitDeriv v (jet v p n)

theorem degree_jet {v p : K[X]} (hv : v.natDegree = 2) (hp : 0 < p.natDegree) (n : ℕ) :
    (jet v p n).natDegree = p.natDegree + n := by
  induction n with
  | zero => simp [jet]
  | succ n ih => rw [jet, degree_step hv (by omega : 0 < (jet v p n).natDegree), ih, Nat.add_assoc]

omit [CharZero K] in
theorem eval_jet {v : K[X]} {x : E} (hx : x′ = aeval x v) (p : K[X]) (n : ℕ) :
    aeval x (jet v p n) = (Differential.deriv^[n]) (aeval x p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [jet, ← deriv_aeval_eq_implicitDeriv x v hx, ih, Function.iterate_succ_apply']

/-- No nontrivial homogeneous linear differential equation over K. -/
theorem no_ode {v p : K[X]} {x : E} (hv : v.natDegree = 2) (hp : 0 < p.natDegree)
    (hx : x′ = aeval x v) (ht : Transcendental K x)
    (c : ℕ → K) (n : ℕ) (hn : c n ≠ 0) :
    (∑ i ∈ Finset.range (n + 1), algebraMap K E (c i) *
      (Differential.deriv^[i]) (aeval x p)) ≠ 0 := by
  let f := fun i => C (c i) * jet v p i
  have hn' : (f n).natDegree = p.natDegree + n := by
    unfold f
    rw [natDegree_C_mul hn, degree_jet hv hp]
  have hlt : (∑ i ∈ Finset.range n, f i).natDegree < (f n).natDegree := by
    apply lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ f (n := p.natDegree + n - 1) ?_)
      (by omega)
    intro i hi
    have hl := Finset.mem_range.mp hi
    unfold f
    apply le_trans (natDegree_mul_le)
    rw [natDegree_C, degree_jet hv hp]
    omega
  have hnz : (∑ i ∈ Finset.range (n + 1), f i) ≠ 0 := by
    apply ne_zero_of_natDegree_gt (n := 0)
    rw [Finset.sum_range_succ, natDegree_add_eq_right_of_natDegree_lt hlt, hn']
    omega
  intro h
  apply hnz
  apply (transcendental_iff.mp ht)
  simpa only [map_sum, f, map_mul, aeval_C, eval_jet hx] using h

theorem square_no_ode {v : K[X]} {x : E} (hv : v.natDegree = 2)
    (hx : x′ = aeval x v) (ht : Transcendental K x)
    (c : ℕ → K) (n : ℕ) (hn : c n ≠ 0) :
    (∑ i ∈ Finset.range (n + 1), algebraMap K E (c i) *
      (Differential.deriv^[i]) (x ^ 2)) ≠ 0 := by
  have e : aeval x ((X : K[X]) ^ 2) = x ^ 2 := by rw [_root_.map_pow, aeval_X]
  have h := no_ode (p := X ^ 2) hv (by simp) hx ht c n hn
  rw [e] at h
  exact h

end RotationImbalanceRiccati
