module
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.BigOperators

/-! # Adding vertex weights by a root of unity and one coefficient

Each copy of a colour has its own endpoint factor. The perturbed copy
carries the vertex variable. Fixed degrees allow one coefficient to pick
the product of those variables, with no dependence on the number of
distinct degrees. Vertices whose degree is divisible by the order of
the root can also be left unweighted.
-/

@[expose] public section
noncomputable section
namespace HomAvoid
open Finset Polynomial

variable {K : Type*} [Field K] {ζ : K} {p d : ℕ}

def factor (ζ y : K) (a : ℕ) : K[X] :=
  if a = 0 then 1 + X * C y else C (ζ ^ a)

theorem cyclic (root : IsPrimitiveRoot ζ p) (d : ℕ) :
    (∑ a ∈ range p, (ζ ^ a) ^ d) = if p ∣ d then (p : K) else 0 := by
  have swap (a : ℕ) : (ζ ^ a) ^ d = (ζ ^ d) ^ a := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  simp_rw [swap]
  by_cases hd : p ∣ d
  · simp [hd, (root.pow_eq_one_iff_dvd d).mpr hd]
  simp only [hd, ite_false]
  have ne : ζ ^ d - 1 ≠ 0 := sub_ne_zero.mpr (mt (root.dvd_of_pow_eq_one _) hd)
  apply mul_right_cancel₀ ne
  rw [geom_sum_mul, zero_mul, ← pow_mul, Nat.mul_comm, pow_mul,
    root.pow_eq_one, one_pow, sub_self]

def tailTerm (d : ℕ) (y : K) : K[X] :=
  C y * ∑ j ∈ range d, (1 + X * C y) ^ j

theorem copies (root : IsPrimitiveRoot ζ p) (hp : 0 < p) (d : ℕ) (y : K) :
    (∑ j : Fin p, (factor ζ y j.val) ^ d) =
      C (if p ∣ d then (p : K) else 0) + X * tailTerm d y := by
  rw [Fin.sum_univ_eq_sum_range (fun a => (factor ζ y a) ^ d), ← cyclic root d,
    map_sum, ← sub_eq_iff_eq_add', ← sum_sub_distrib]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hp)]
  · simp only [factor, ↓reduceIte, pow_zero, one_pow, map_one, tailTerm]
    rw [← mul_geom_sum, add_sub_cancel_left, mul_assoc]
  · intro j _ ne
    simp [factor, ne]

def order (p d : ℕ) : ℕ := if p ∣ d then 0 else 1

def leading (p d : ℕ) (y : K) : K := if p ∣ d then p else (d : K) * y

theorem primary (root : IsPrimitiveRoot ζ p) (hp : 0 < p) (d : ℕ) (y : K) :
    ∃ f : K[X], (∑ j : Fin p, (factor ζ y j.val) ^ d) = X ^ order p d * f ∧
      constantCoeff f = leading p d y := by
  rw [copies root hp]
  by_cases h : p ∣ d
  · refine ⟨C (p : K) + X * tailTerm d y, by simp [order, h], ?_⟩
    rw [map_add, map_mul]
    simp [h, leading]
  · refine ⟨tailTerm d y, by simp [order, h], ?_⟩
    unfold tailTerm
    rw [map_mul, map_sum]
    simp only [map_pow, map_add, map_mul, map_one, show constantCoeff (X : K[X]) = 0 by simp,
      show constantCoeff (C y) = y by simp,
      zero_mul, add_zero, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, leading,
      h, ite_false]
    exact mul_comm _ _

section Joint
variable {I A : Type*} [Fintype I] [DecidableEq I]

theorem extract (root : IsPrimitiveRoot ζ p) (hp : 0 < p) (δ : I → ℕ) (y : I → K) :
    (∑ f : I → Fin p, ∏ i, (factor ζ (y i) (f i).val) ^ δ i).coeff
      (∑ i, order p (δ i)) = ∏ i, leading p (δ i) (y i) := by
  choose g form first using fun i => primary root hp (δ i) (y i)
  rw [← Fintype.prod_sum (κ := fun _ : I => Fin p)
    (fun i a => (factor ζ (y i) a.val) ^ δ i)]
  simp_rw [form]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, coeff_X_pow_mul']
  simp only [le_refl, ↓reduceIte, Nat.sub_self]
  change constantCoeff (∏ i, g i) = _
  rw [map_prod]
  exact prod_congr rfl fun i _ => first i

theorem combine (root : IsPrimitiveRoot ζ p) (hp : 0 < p) (δ : I → ℕ)
    (S : Finset A) (c : A → K) (y : A → I → K) :
    (∑ a ∈ S, C (c a) *
      ∑ f : I → Fin p, ∏ i, (factor ζ (y a i) (f i).val) ^ δ i).coeff
      (∑ i, order p (δ i)) = ∑ a ∈ S, c a * ∏ i, leading p (δ i) (y a i) := by
  rw [finsetSum_coeff]
  exact sum_congr rfl fun a _ => by rw [coeff_C_mul, extract root hp]

theorem transfer [CharZero K] (root : IsPrimitiveRoot ζ p) (hp : 0 < p)
    (δ : I → ℕ) (avoids : ∀ i, ¬ p ∣ δ i) (S : Finset A) (c : A → K)
    (y : A → I → K)
    (h : (∑ a ∈ S, C (c a) *
      ∑ f : I → Fin p, ∏ i, (factor ζ (y a i) (f i).val) ^ δ i) = 0) :
    ∑ a ∈ S, c a * ∏ i, y a i = 0 := by
  have nz : (∏ i, (δ i : K)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i _
    exact Nat.cast_ne_zero.mpr fun he => avoids i (he ▸ dvd_zero p)
  have eq := (combine root hp δ S c y).symm
  rw [h, coeff_zero] at eq
  apply mul_left_cancel₀ nz
  rw [mul_zero, mul_sum]
  refine Eq.trans (sum_congr rfl (fun a _ => ?_)) eq
  simp only [leading, avoids, ite_false, prod_mul_distrib, mul_left_comm]

end Joint
end HomAvoid
