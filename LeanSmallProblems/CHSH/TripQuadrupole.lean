module
public import LeanSmallProblems.CHSH.TripProfiles

/-! # Encoding a real traceless quadratic form in one three-qubit state -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.W.Coherent

open scoped RealInnerProductSpace
open CHSH.Quantum Spin
set_option synthInstance.maxSize 4096
variable {I : Type*} {n : I → Vec} {p u v : ℝ}

/-- The diagonal of the traceless matrix is (a,b-a,-b).
The other three coordinates are the entries xy, yz and zx. -/
def action (k : Features) (n : Vec) : Vec :=
  vec (k 0 * X n + k 2 * Y n + k 4 * Z n)
      (k 2 * X n + (k 1 - k 0) * Y n + k 3 * Z n)
      (k 4 * X n + k 3 * Y n - k 1 * Z n)

def power (k : Features) :=
  k 0 ^ 2 - k 0 * k 1 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 + k 4 ^ 2

theorem evaluate (k : Features) (n : Vec) : ⟪n, action k n⟫ = ⟪k, feature n⟫ := by
  obtain ⟨a, b, d, e, f⟩ := entries n
  rw [dot_vec, dot_five, a, b, d, e, f, diff1, diff2]
  simp [action, vec, X, Y, Z]
  ring

theorem power_range (k : Features) : 0 ≤ power k ∧ 2 * power k ≤ 3 * ⟪k, k⟫ := by
  rw [dot_five, power]
  constructor <;> linarith only [sq_nonneg (k 0 + k 1), sq_nonneg (k 0 - k 1),
    sq_nonneg (k 2), sq_nonneg (k 3), sq_nonneg (k 4)]

/-- Register order is Alice, Bob, Carol, then the real and imaginary components. -/
def ket (u v : ℝ) (k : Features) : Space :=
  pair (pair (pair (pair ( - k 4 / 2) (k 3 / 2)) (realKet (u + k 1 / 2)))
      (pair (realKet (v + k 1 / 2)) (pair (k 4 / 2) (k 3 / 2))))
    (pair (pair (realKet (u + v - k 1 / 2)) (pair ( - k 4 / 2) ( - k 3 / 2)))
      (pair (pair ( - k 4 / 2) ( - k 3 / 2)) (pair (k 0 - k 1 / 2) (k 2))))

def normSq (u v : ℝ) (k : Features) := 2 * S u v + power k

theorem ket_norm (u v : ℝ) (k : Features) : ⟪ket u v k, ket u v k⟫ = normSq u v k := by
  simp only [ket, realKet, normSq, S, power, dot, fst, snd]
  simp
  ring_nf
  simp only [sq_abs]
  ring

def second (k : Features) (n : Vec) :=
  ⟪action k n, action k n⟫ - power k * ⟪n, n⟫

set_option maxHeartbeats 3000000 in
-- Check all phases and the quadratic remainder before normalization.
theorem ket_left (u v : ℝ) (k : Features) (n : Vec) :
    ⟪ref n (ket u v k), bob n (ket u v k)⟫ =
      2 * v * (u + v) * ⟪n, n⟫ + 2 * u * ⟪n, action k n⟫ + second k n := by
  rw [second, dot_vec, dot_vec, dot_vec]
  simp [ket, realKet, ref, bob, sigma_apply, lift_apply, imag_apply,
    WithLp.prod_inner_apply, flip, vec, action, power, X, Y, Z]
  ring

set_option maxHeartbeats 3000000 in
-- Check Carol's score on exactly the same state.
theorem ket_right (u v : ℝ) (k : Features) (n : Vec) :
    ⟪ref n (ket u v k), carol n (ket u v k)⟫ =
      2 * u * (u + v) * ⟪n, n⟫ + 2 * v * ⟪n, action k n⟫ + second k n := by
  rw [second, dot_vec, dot_vec, dot_vec]
  simp [ket, realKet, ref, carol, sigma_apply, lift_apply, imag_apply,
    WithLp.prod_inner_apply, flip, vec, action, power, X, Y, Z]
  ring

end CHSH.Trip.W.Coherent
