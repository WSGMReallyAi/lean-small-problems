module
public import LeanSmallProblems.CHSH.GapSource
public import LeanSmallProblems.CHSH.Qubit
public import Mathlib.Tactic.Module

/-! # One fixed pair of real qubits and commuting binary Kraus measurements -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Gap

open CHSH.Centered CHSH.Quantum
open scoped RealInnerProductSpace

namespace Device

def sign (b : Bool) : ℝ := if b then 1 else -1

theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

def bell : Q := ket (√2 / 2) 0 0 (√2 / 2)

theorem norm_bell : ⟪bell, bell⟫ = 1 := by
  simp only [dot, bell, ket0, ket1, ket2, ket3]
  linear_combination (Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)) / 2

theorem unit_bell : ‖bell‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, norm_bell]

theorem fair_first (a b : ℝ) : ⟪bell, alice a b bell⟫ = 0 := by
  simp [dot, alice, bell]

theorem fair_second (x y : ℝ) : ⟪bell, bob x y bell⟫ = 0 := by
  simp [dot, bob, bell]

theorem cross_bell (a b x y : ℝ) :
    ⟪bell, bob x y (alice a b bell)⟫ = a * x + b * y := by
  simp [dot, alice, bob, bell]
  linear_combination (a * x + b * y) *
    (Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)) / 2

def test (a b : ℝ) : Op Q := (2 : ℝ)⁻¹ • (LinearMap.id + alice a b)

theorem test_apply (a b : ℝ) (w : Q) : test a b w = (2 : ℝ)⁻¹ • (w + alice a b w) := rfl

theorem test_idem {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) (v : Q) :
    test a b (test a b v) = test a b v := by
  have hh : alice a b (alice a b v) = v := by
    apply ext4 <;> simp [alice]
    · linear_combination v 0 * h
    · linear_combination v 1 * h
    · linear_combination v 2 * h
    linear_combination v 3 * h
  rw [test_apply, test_apply, map_smul, map_add, hh]
  module

theorem test_symm {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) (v w : Q) :
    ⟪test a b v, w⟫ = ⟪v, test a b w⟫ := by
  rw [test_apply, test_apply, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, (alice_obs h).symm]

theorem opposite (a b : ℝ) (v : Q) :
    test a b v + test (-a) (-b) v = v := by
  have hh : alice (-a) (-b) v = -alice a b v := by
    apply ext4 <;> simp [alice] <;> ring
  rw [test_apply, test_apply, hh]
  module

def apparatus (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : Probe Bool Q where
  P := test a b
  Q j := test (sign j * a) (sign j * (-b))
  idem := test_idem h
  symm := test_symm h
  idemQ j := test_idem (by rw [mul_pow,mul_pow,sign_sq,neg_sq,one_mul,one_mul,h])
  symmQ j := test_symm (by rw [mul_pow,mul_pow,sign_sq,neg_sq,one_mul,one_mul,h])
  total v := by simpa [Fintype.sum_bool, sign] using opposite a (-b) v

def kappa (x y : ℝ) := √(1 + √(1 - (x ^ 2 + y ^ 2)))

theorem kappa_pos (x y : ℝ) : 0 < kappa x y := by unfold kappa; positivity

theorem coefficients {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1) (j : Bool) :
    (kappa x y / 2) ^ 2 + (sign j / (2 * kappa x y)) ^ 2 * (x ^ 2 + y ^ 2) = 1 / 2 ∧
      2 * (kappa x y / 2) * (sign j / (2 * kappa x y)) = sign j / 2 := by
  have hp := kappa_pos x y
  have hu : kappa x y ^ 2 = 1 + √(1 - (x ^ 2 + y ^ 2)) :=
    Real.sq_sqrt (by positivity)
  have hv : (kappa x y ^ 2 - 1) ^ 2 = 1 - (x ^ 2 + y ^ 2) := by
    rw [hu, add_sub_cancel_left, Real.sq_sqrt (sub_nonneg.mpr h)]
  constructor
  · rw [div_pow (sign j), sign_sq]
    field_simp
    linarith
  field_simp

end Device

end CHSH.Gap
