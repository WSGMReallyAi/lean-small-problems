module
public import LeanSmallProblems.CHSH.TripPauli

/-! # A three-qubit family with a perturbation detecting anisotropy -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip

open scoped RealInnerProductSpace
open CHSH.Quantum Spin

namespace W

set_option synthInstance.maxSize 4096

/-- Three qubit registers and the common real-imaginary pair. -/
abbrev Space := D (D (D Plane))

def flip (n : Vec) := vec (X n) (Y n) ( - Z n)
def ref (n : Vec) : Op Space := sigma (lift (lift imag)) n
def bob (n : Vec) : Op Space := lift (sigma (lift imag) (flip n))
def carol (n : Vec) : Op Space := lift (lift (sigma imag (flip n)))

theorem pair_law {n m : Vec} (hn : ⟪n, n⟫ = 1) (hm : ⟪m, m⟫ = 1) :
    Spin.Pair (ref n) (ref m) (bob n) (carol m) ⟪n, m⟫ where
  ha := base.lifted.lifted.obs hn
  hd := base.lifted.lifted.obs hm
  hb := lift_obs (base.lifted.obs ((obs_neg n).trans hn))
  hc := lift_obs (lift_obs (base.obs ((obs_neg m).trans hm)))
  ab := sigma_comm (phase _ _) _
  ac := sigma_comm (lift_commute (phase _ _)) _
  db := sigma_comm (phase _ _) _
  dc := sigma_comm (lift_commute (phase _ _)) _
  bc := lift_commute (sigma_comm (phase _ _) _)
  spin := base.lifted.lifted.anti n m

def realKet (u : ℝ) : Plane := pair u 0

def raw (u v k : ℝ) : Space :=
  pair (pair (pair 0 (realKet u)) (pair (realKet v) 0))
       (pair (pair (realKet (u + v)) 0) (pair 0 (realKet k)))

def S (u v : ℝ) := u ^ 2 + u * v + v ^ 2
def spread (n : Vec) := X n ^ 2 - Y n ^ 2

theorem raw_norm (u v k : ℝ) : ⟪raw u v k, raw u v k⟫ = 2 * S u v + k ^ 2 := by
  simp only [raw, realKet, S, dot, fst, snd, inner_zero_left]
  simp
  ring

set_option maxHeartbeats 800000 in
-- Expand both local actions on all real and imaginary components in one identity.
theorem raw_left (u v k : ℝ) (n : Vec) :
    ⟪ref n (raw u v k), bob n (raw u v k)⟫ =
      2 * v * (u + v) * ⟪n, n⟫ + 2 * k * u * spread n - k ^ 2 * Z n ^ 2 := by
  rw [dot_vec]
  simp [raw, realKet, ref, bob, sigma_apply, lift_apply, imag_apply,
    WithLp.prod_inner_apply, flip, vec, spread, X, Y, Z]
  ring_nf
  simp only [sq_abs]
  ring

set_option maxHeartbeats 800000 in
-- Expand both local actions on all real and imaginary components in one identity.
theorem raw_right (u v k : ℝ) (n : Vec) :
    ⟪ref n (raw u v k), carol n (raw u v k)⟫ =
      2 * u * (u + v) * ⟪n, n⟫ + 2 * k * v * spread n - k ^ 2 * Z n ^ 2 := by
  rw [dot_vec]
  simp [raw, realKet, ref, carol, sigma_apply, lift_apply, imag_apply,
    WithLp.prod_inner_apply, flip, vec, spread, X, Y, Z]
  ring_nf
  simp only [sq_abs]
  ring

def psi (u v k : ℝ) : Space := (Real.sqrt (2 * S u v + k ^ 2))⁻¹ • raw u v k

variable {u v : ℝ}

theorem psi_unit (hp : 0 < S u v) (k : ℝ) : ⟪psi u v k, psi u v k⟫ = 1 := by
  rw [psi, real_inner_smul_left, real_inner_smul_right, raw_norm, ← mul_assoc,
    ← sq, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]

theorem psi_left (hp : 0 < S u v) (k : ℝ) {n : Vec} (hn : ⟪n, n⟫ = 1) :
    ⟪psi u v k, ref n (bob n (psi u v k))⟫ =
      (2 * v * (u + v) + 2 * k * u * spread n - k ^ 2 * Z n ^ 2) / (2 * S u v + k ^ 2) := by
  rw [← (pair_law hn hn).ha.symm, psi, map_smul, map_smul,
    real_inner_smul_left, real_inner_smul_right, raw_left, hn, mul_one, ← mul_assoc,
    ← sq, inv_pow, Real.sq_sqrt (by positivity), div_eq_inv_mul]

theorem psi_right (hp : 0 < S u v) (k : ℝ) {n : Vec} (hn : ⟪n, n⟫ = 1) :
    ⟪psi u v k, ref n (carol n (psi u v k))⟫ =
      (2 * u * (u + v) + 2 * k * v * spread n - k ^ 2 * Z n ^ 2) / (2 * S u v + k ^ 2) := by
  rw [← (pair_law hn hn).ha.symm, psi, map_smul, map_smul,
    real_inner_smul_left, real_inner_smul_right, raw_right, hn, mul_one, ← mul_assoc,
    ← sq, inv_pow, Real.sq_sqrt (by positivity), div_eq_inv_mul]

end W

end CHSH.Trip
