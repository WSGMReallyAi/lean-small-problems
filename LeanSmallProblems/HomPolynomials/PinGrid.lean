module
public import Mathlib.Combinatorics.Nullstellensatz

/-! # Small positive integer specialisations of a nonzero polynomial

A maximal total-degree exponent determines one small grid in each
coordinate. The total cost of the extra samples is at most the degree,
even when a nonzero coefficient below the top degree is the witness.
-/

@[expose] public section
namespace HomGrid
open Finset MvPolynomial

variable {I K A : Type*} [Field K] [CharZero K] {R : ℕ}

/-- A translated rectangular grid selected by one top exponent. -/
theorem rectangle [Finite I] (P : MvPolynomial I K) (a : I →₀ ℕ)
    (nz : P.coeff a ≠ 0) (top : P.totalDegree = a.degree) (b : I → ℕ) :
    ∃ x : I → ℕ, (∀ i, b i ≤ x i ∧ x i ≤ b i + a i) ∧
      eval (fun i => (x i : K)) P ≠ 0 := by
  classical
  let grid (i : I) := (range (a i + 1)).image (fun k => ((b i + k : ℕ) : K))
  have size (i) : a i < (grid i).card := by
    have inj : Function.Injective (fun k : ℕ => ((b i + k : ℕ) : K)) :=
      fun _ _ h => Nat.add_left_cancel (Nat.cast_injective h)
    unfold grid
    rw [card_image_of_injective _ inj, card_range]
    exact Nat.lt_succ_self _
  obtain ⟨y,hy,v⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero P a nz top grid size
  have pick (i) : ∃ n : ℕ, (b i ≤ n ∧ n ≤ b i + a i) ∧ (n : K) = y i := by
    obtain ⟨k,hk,eq⟩ := mem_image.mp (hy i)
    exact ⟨b i + k, ⟨Nat.le_add_right _ _,Nat.add_le_add_left
      (Nat.le_of_lt_succ (mem_range.mp hk)) _⟩,eq⟩
  choose x rangeX same using pick
  exact ⟨x,rangeX,by rwa [show (fun i => (x i : K)) = y from funext same]⟩

variable [Fintype I]

/-- The baseline can be different in every coordinate. -/
theorem shifted (P : MvPolynomial I K) (nz : P ≠ 0) (b : I → ℕ) :
    ∃ x : I → ℕ, (∀ i, b i ≤ x i) ∧ (∑ i, x i) ≤ P.totalDegree + ∑ i, b i ∧
      eval (fun i => (x i : K)) P ≠ 0 := by
  obtain ⟨a,ha,top⟩ := exists_mem_eq_sup P.support (support_nonempty.mpr nz)
    (fun m => m.degree)
  have t : P.totalDegree = a.degree := top
  obtain ⟨x,hx,val⟩ := rectangle P a (mem_support_iff.mp ha) t b
  refine ⟨x,fun i => (hx i).1,?_,val⟩
  rw [t,Finsupp.degree_eq_sum,add_comm,← sum_add_distrib]
  exact sum_le_sum fun i _ => (hx i).2

/-- At least one copy of each colour, at most R extra copies in all. -/
theorem positive (P : MvPolynomial I K) (nz : P ≠ 0) (bound : P.totalDegree ≤ R) :
    ∃ x : I → ℕ, (∀ i, 1 ≤ x i) ∧ (∑ i, x i) ≤ R + Fintype.card I ∧
      eval (fun i => (x i : K)) P ≠ 0 := by
  obtain ⟨x,hx,cost,val⟩ := shifted P nz (fun _ => 1)
  exact ⟨x,hx, le_trans (by simpa using cost) (Nat.add_le_add_right bound _),val⟩

/-- A nonzero sum of coefficients on a fibre of the exponent map suffices.
The designated exponent need not have maximum degree. -/
theorem detect [DecidableEq I] (S : Finset A) (c : A → K) (m : A → I →₀ ℕ)
    (bound : ∀ a ∈ S, (m a).degree ≤ R) (t : I →₀ ℕ)
    (nz : (∑ a ∈ S, if m a = t then c a else 0) ≠ 0) :
    ∃ x : I → ℕ, (∀ i, 1 ≤ x i) ∧ (∑ i, x i) ≤ R + Fintype.card I ∧
      eval (fun i => (x i : K)) (∑ a ∈ S, monomial (m a) (c a)) ≠ 0 := by
  apply positive
  · intro h
    have eq := congrArg (fun p : MvPolynomial I K => p.coeff t) h
    apply nz
    simpa using eq
  · apply le_trans (totalDegree_finsetSum _ _)
    exact Finset.sup_le fun a ha => (totalDegree_monomial_le _ _).trans (bound a ha)

/-- Each object contributes at least D incidences to one of the colour
classes. The sum of the capacities therefore controls the object count. -/
theorem incidence [DecidableEq I] (S : Finset A) (w : A → ℕ) (label : A → I)
    {D : ℕ} (low : ∀ a ∈ S, D ≤ w a) (cap : I → ℕ)
    (mass : ∀ i, (∑ a ∈ S with label a = i, w a) ≤ cap i) :
    S.card * D ≤ ∑ i, cap i := by
  calc
    _ = ∑ _a ∈ S, D := by simp
    _ ≤ ∑ a ∈ S, w a := sum_le_sum low
    _ = ∑ i, ∑ a ∈ S with label a = i, w a := by
      simp_rw [sum_filter]
      rw [sum_comm]
      simp
    _ ≤ _ := sum_le_sum fun i _ => mass i

end HomGrid
