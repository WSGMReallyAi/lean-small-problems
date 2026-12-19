module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite Fourier compression and a trace bound via a rectangular factorization. -/

@[expose] public section
noncomputable section
namespace Gill.Fourier
open Finset Matrix ComplexConjugate
variable {N t k : ℕ} {ω : ℂ}

private theorem unit (h : IsPrimitiveRoot ω N) (hn : N ≠ 0) : ‖ω‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hn).mp
  rw [← norm_pow, h.pow_eq_one, norm_one, one_pow]

private theorem orth (h : IsPrimitiveRoot ω N) {u v : ℕ} (hu : u < N) (hv : v < N) :
    ∑ m ∈ range N, (ω^m)^u * conj ((ω^m)^v) = if u = v then (N : ℂ) else 0 := by
  have hu' := unit h (by omega)
  by_cases e : u = v
  · subst u
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hu']
    simp
  rw [ite_eq_right e]
  have ne : ω^u * conj (ω^v) ≠ 1 := by
    intro eq
    apply e
    apply h.pow_inj hu hv
    have aux := congrArg (fun z => z * ω^v) eq
    rw [mul_assoc, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_pow, hu'] at aux
    simpa using aux
  calc
    _ = ∑ m ∈ range N, (ω^u * conj (ω^v)) ^ m := by
      apply sum_congr rfl
      intro m _
      rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
        Nat.mul_comm m u, Nat.mul_comm m v]
    _ = 0 := by
      rw [geom_sum_eq ne, mul_pow, ← map_pow, ← pow_mul, ← pow_mul, Nat.mul_comm u N,
        Nat.mul_comm v N, pow_mul, pow_mul, h.pow_eq_one]
      simp

private def poly (x : Fin (t + 1) → ℂ) (z : ℂ) : ℂ := ∑ j, x j * z^j.val

private theorem form (ω : ℂ) (g : ℂ → ℂ) (H : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ)
    (kernel : ∀ i j : Fin (t + 1), ∑ m ∈ range N,
      g (ω^m) * (ω^m)^j.val * conj ((ω^m)^i.val) = N * H i j) (x : Fin (t + 1) → ℂ) :
    ∑ m ∈ range N, g (ω^m) * ((‖poly x (ω^m)‖ ^ 2 : ℝ) : ℂ) =
      N * ∑ i, (H *ᵥ x) i * conj (x i) := by
  have term (z : ℂ) : g z * ((‖poly x z‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, (g z * z^j.val * conj (z^i.val)) * x j * conj (x i) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    unfold poly
    rw [map_sum, mul_sum, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [sum_mul, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [map_mul]
    ring
  simp_rw [term]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  change _ = _ * ((∑ j, H i j * x j) * conj (x i))
  rw [sum_mul, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul, ← sum_mul, kernel]
  ring

private theorem parseval (h : IsPrimitiveRoot ω N) (hn : t < N) (x : Fin (t + 1) → ℂ) :
    ∑ m ∈ range N, ‖poly x (ω^m)‖ ^ 2 = N * ∑ i, ‖x i‖ ^ 2 := by
  have e := form (N := N) ω (fun _ => 1) 1 (fun i j => by
    simp only [one_mul, orth h (show j.val < N by omega) (show i.val < N by omega)]
    simp [Matrix.one_apply, ← Fin.ext_iff, eq_comm]) x
  simp only [one_mul, one_mulVec, Complex.mul_conj, Complex.normSq_eq_norm_sq] at e
  exact_mod_cast e

private def coeff (a : ℕ → ℂ) (t : ℕ) (z : ℂ) :=
  conj (z^t) * ∑ s ∈ range (2 * t + 1), z^s * a s

private theorem kernel (h : IsPrimitiveRoot ω N) (hn : 3 * t < N) (a : ℕ → ℂ)
    (i j : Fin (t + 1)) :
    ∑ m ∈ range N, coeff a t (ω^m) * (ω^m)^j.val * conj ((ω^m)^i.val) =
      N * a (t + i.val - j.val) := by
  unfold coeff
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  have inner (s : ℕ) (hs : s ∈ range (2 * t + 1)) :
      ∑ m ∈ range N, conj ((ω^m)^t) * ((ω^m)^s * a s) * (ω^m)^j.val *
        conj ((ω^m)^i.val) = if s = t + i.val - j.val then N * a s else 0 := by
    have hs' := mem_range.mp hs
    calc
      _ = (∑ m ∈ range N, (ω^m)^(s+j.val) * conj ((ω^m)^(t+i.val))) * a s := by
        rw [sum_mul]
        apply sum_congr rfl
        intro m _
        rw [pow_add, pow_add, map_mul]
        ring
      _ = _ := by
        rw [orth h (by omega) (by omega)]
        split_ifs <;> first | rfl | omega | simp
  rw [sum_congr rfl inner, sum_ite_eq']
  simp [show t + i.val - j.val < 2 * t + 1 by omega]

private theorem eigen_bound (a : ℕ → ℂ) (H : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ)
    (entries : ∀ i j, H i j = a (t + i.val - j.val))
    {M : ℝ} (bound : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ s ∈ range (2 * t + 1), z^s * a s‖ ≤ M)
    (μ : ℂ) (x : Fin (t + 1) → ℂ) (hx : x ≠ 0) (e : H *ᵥ x = μ • x) :
    ‖μ‖ ≤ M := by
  let N := 3 * t + 1
  have hn : 3 * t < N := by unfold N; omega
  have np : 0 < N := by omega
  obtain ⟨ω,hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω N :=
    ⟨_,Complex.isPrimitiveRoot_exp N np.ne'⟩
  have one (m : ℕ) : ‖ω^m‖ = 1 := by rw [norm_pow, unit hω np.ne', one_pow]
  let B := fun m : ℕ => ‖poly x (ω^m)‖ ^ 2
  let D := ∑ i, ‖x i‖ ^ 2
  have dp : 0 < D := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    change x i ≠ 0 at hi
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,pow_pos (norm_pos_iff.mpr hi) _⟩
  have eq := form (N := N) ω (coeff a t) H (fun i j => by
    rw [entries]; exact kernel hω hn a i j) x
  rw [e] at eq
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc μ, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← mul_sum, ← Complex.ofReal_sum] at eq
  have est : ‖(N : ℂ) * (μ * (D : ℂ))‖ ≤ M * (N * D) := by
    rw [← eq]
    apply (norm_sum_le _ _).trans
    have ps : ∑ m ∈ range N, B m = N * D := parseval hω (by omega) x
    rw [← ps, mul_sum]
    apply sum_le_sum
    intro m _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold coeff
    rw [norm_mul, Complex.norm_conj, norm_pow, one m, one_pow, one_mul]
    exact bound _ (one m)
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg dp.le, mul_left_comm] at est
  exact le_of_mul_le_mul_right est (by positivity)

private theorem trace_bound (A : Matrix (Fin (t + 1)) (Fin k) ℂ)
    (B : Matrix (Fin k) (Fin (t + 1)) ℂ) {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ z : ℂ, ∀ x : Fin (t + 1) → ℂ, x ≠ 0 → (A * B) *ᵥ x = z • x → ‖z‖ ≤ M) :
    ‖(A * B).trace‖ ≤ k * M := by
  -- The smaller matrix B * A has at most k roots counted with multiplicity.
  let p := (B * A).charpoly
  have root (z : ℂ) (hz : z ∈ p.roots) : ‖z‖ ≤ M := by
    by_cases ez : z = 0
    · simpa [ez] using hm
    have he : Module.End.HasEigenvalue (B * A).toLin' z := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_toLin']
      exact Polynomial.isRoot_of_mem_roots hz
    obtain ⟨x,hx⟩ := he.exists_hasEigenvector
    have eq := hx.apply_eq_smul
    rw [toLin'_apply, ← mulVec_mulVec] at eq
    apply h z (A *ᵥ x)
    · intro bad
      rw [bad,mulVec_zero] at eq
      exact (smul_ne_zero ez hx.2) eq.symm
    · rw [← mulVec_mulVec, eq, mulVec_smul]
  rw [trace_mul_comm, Matrix.trace_eq_sum_roots_charpoly]
  apply (norm_multiset_sum_le _).trans
  have last : p.roots.card ≤ k := by
    simpa [p] using Polynomial.card_roots' p
  calc
    _ ≤ (p.roots.map (fun x => ‖x‖)).card • M := by
      apply Multiset.sum_le_card_nsmul
      intro r hr
      obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hr
      exact root z hz
    _ ≤ _ := by
      rw [Multiset.card_map, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast last) hm

/-- A polynomial bound and a factorization of its central coefficient matrix
give decay of the central coefficient, with the inner dimension as prefactor. -/
theorem central (a : ℕ → ℂ) (A : Matrix (Fin (t + 1)) (Fin k) ℂ)
    (B : Matrix (Fin k) (Fin (t + 1)) ℂ)
    (entries : ∀ i j, (A * B) i j = a (t + i.val - j.val)) {M : ℝ} (hm : 0 ≤ M)
    (bound : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ s ∈ range (2 * t + 1), z^s * a s‖ ≤ M) :
    (t + 1 : ℝ) * ‖a t‖ ≤ k * M := by
  have e : (A * B).trace = ((t + 1 : ℕ) : ℂ) * a t := by
    simp [Matrix.trace, diag_apply, entries]
  have h := trace_bound A B hm (eigen_bound a (A * B) entries bound)
  rw [e, norm_mul, Complex.norm_natCast, Nat.cast_add, Nat.cast_one] at h
  exact h

end Gill.Fourier
