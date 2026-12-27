module
public import LeanSmallProblems.CHSH.TensorSpin
public import LeanSmallProblems.CHSH.TripSupport

/-! # The realification of a tensor product of spin one-half systems -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip

open scoped RealInnerProductSpace
open CHSH.Quantum Spin

namespace W

abbrev Plane := D ℝ
abbrev Vec := Next Plane

def vec (x y z : ℝ) : Vec := WithLp.toLp 2 (z, pair x y)
def X (n : Vec) := n.snd.fst
def Y (n : Vec) := n.snd.snd
def Z (n : Vec) := n.fst

theorem dot_vec (n m : Vec) : ⟪n, m⟫ =
    X n * X m + Y n * Y m + Z n * Z m := by
  simp [X, Y, Z, WithLp.prod_inner_apply]
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Imag (J : Op H) : Prop where
  skew : ∀ x y, ⟪J x, y⟫ = -⟪x, J y⟫
  sq : ∀ x, J (J x) = -x

def imag : Op Plane where
  toFun v := pair ( - v.snd) v.fst
  map_add' := by intros; apply extD <;> simp [add_comm]
  map_smul' := by intros; apply extD <;> simp

theorem imag_apply (v : Plane) : imag v = pair ( - v.snd) v.fst := rfl

theorem base : Imag imag where
  skew x y := by simp [imag_apply, WithLp.prod_inner_apply]
  sq x := by apply extD <;> simp [imag_apply]

variable {J : Op H}

theorem Imag.lifted (h : Imag J) : Imag (lift J) where
  skew x y := by
    simp only [dot, lift_apply, fst, snd, h.skew]
    ring
  sq x := by apply extD <;> simp [lift_apply, h.sq]

def sigma (J : Op H) (n : Vec) : Op (D H) where
  toFun v := pair
    (Z n • v.fst + X n • v.snd - Y n • J v.snd)
    (X n • v.fst + Y n • J v.fst - Z n • v.snd)
  map_add' := by intros; apply extD <;> simp <;> module
  map_smul' := by intros; apply extD <;> simp <;> module

theorem sigma_apply (J : Op H) (n : Vec) (v : D H) :
    sigma J n v = pair
    (Z n • v.fst + X n • v.snd - Y n • J v.snd)
    (X n • v.fst + Y n • J v.fst - Z n • v.snd) := rfl

theorem Imag.symm (h : Imag J) (n : Vec) (u v : D H) :
    ⟪sigma J n u, v⟫ = ⟪u, sigma J n v⟫ := by
  simp only [dot, sigma_apply, fst, snd, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h.skew]
  ring

theorem Imag.anti (h : Imag J) (n m : Vec) (v : D H) :
    sigma J n (sigma J m v) + sigma J m (sigma J n v) = (2 * ⟪n, m⟫) • v := by
  apply extD <;>
    simp [X, Y, Z, sigma_apply, h.sq] <;> module

theorem Imag.obs (h : Imag J) {n : Vec} (hn : ⟪n, n⟫ = 1) :
    Observable (sigma J n) := by
  refine ⟨h.symm n, fun v => ?_⟩
  have e := congrArg (fun x => ⟪v, x⟫) (h.anti n n v)
  simp only [inner_add_right, real_inner_smul_right, hn, ← h.symm n v] at e
  linarith only [e]

theorem sigma_comm {T : Op H} (e : Function.Commute J T) (n : Vec) :
    Function.Commute (sigma J n) (lift T) := by
  intro v
  apply extD <;>
    simp [lift_apply, sigma_apply, e v.fst, e v.snd]

theorem phase (J : Op H) (n : Vec) :
    Function.Commute (lift J) (sigma J n) :=
  (sigma_comm (Function.Commute.refl (⇑J)) n).symm

theorem obs_neg (n : Vec) :
    ⟪vec (X n) (Y n) ( - Z n), vec (X n) (Y n) ( - Z n)⟫ = ⟪n, n⟫ := by
  rw [dot_vec, dot_vec]
  simp [vec, X, Y, Z]

end W

end CHSH.Trip
