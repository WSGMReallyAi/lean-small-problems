module
public import LeanSmallProblems.CHSH.GapQubit

/-! # Closed formula for a binary instrument and all of its Born probabilities -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Gap

open CHSH.Centered CHSH.Quantum
open scoped RealInnerProductSpace

namespace Device

def root (x y : ℝ) (j : Bool) : Op Q :=
  (kappa x y / 2) • LinearMap.id + (sign j / (2 * kappa x y)) • bob x y

theorem root_apply (x y : ℝ) (j : Bool) (v : Q) :
    root x y j v = (kappa x y / 2) • v + (sign j / (2 * kappa x y)) • bob x y v := rfl

theorem root_comm (x y a b : ℝ) (j : Bool) (v : Q) :
    root x y j (test a b v) = test a b (root x y j v) := by
  have h := local_comm a b x y v
  simp only [test_apply, root_apply, map_smul, map_add, h]
  module

variable {x y : ℝ}

theorem root_symm (h : x ^ 2 + y ^ 2 ≤ 1) (j : Bool) (v w : Q) :
    ⟪root x y j v, w⟫ = ⟪v, root x y j w⟫ := by
  rw [root_apply, root_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, (bob_obs h).symm]

theorem bob_square (x y : ℝ) (v : Q) :
    bob x y (bob x y v) = (x ^ 2 + y ^ 2) • v := by
  apply ext4 <;> simp [bob] <;> ring

theorem root_square (h : x ^ 2 + y ^ 2 ≤ 1) (j : Bool) (v : Q) :
    root x y j (root x y j v) =
      (1 / 2 : ℝ) • v + (sign j / 2) • bob x y v := by
  conv_rhs =>
    rw [← (coefficients h j).1, ← (coefficients h j).2]
  simp only [root_apply, map_add, map_smul, bob_square]
  module

theorem inner_root (h : x ^ 2 + y ^ 2 ≤ 1) (j : Bool) (v w : Q) :
    ⟪root x y j v, root x y j w⟫ = ⟪v, w⟫ / 2 + sign j / 2 * ⟪v, bob x y w⟫ := by
  rw [root_symm h, root_square h, inner_add_right, real_inner_smul_right,
    real_inner_smul_right]
  ring

theorem complete (h : x ^ 2 + y ^ 2 ≤ 1) (v w : Q) :
    ∑ j, ⟪root x y j v, root x y j w⟫ = ⟪v, w⟫ := by
  simp only [Fintype.sum_bool, inner_root h, sign, Bool.false_eq_true, ite_false, ite_true]
  ring

theorem mass (h : x ^ 2 + y ^ 2 ≤ 1) (j : Bool) :
    ‖root x y j bell‖ ^ 2 = 1 / 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_root h, norm_bell, fair_second]
  ring

theorem prob (h : x ^ 2 + y ^ 2 ≤ 1) {a b : ℝ} (he : a ^ 2 + b ^ 2 = 1) (j : Bool) :
    ‖test a b (root x y j bell)‖ ^ 2 = (1 + sign j * (a * x + b * y)) / 4 := by
  rw [← real_inner_self_eq_norm_sq, test_symm he, test_idem he, ← root_comm, inner_root h,
    test_apply, real_inner_smul_right, inner_add_right, norm_bell, fair_first, map_smul,
    map_add, real_inner_smul_right, inner_add_right, fair_second, cross_bell]
  ring

end Device

end CHSH.Gap
