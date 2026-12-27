module
public import LeanSmallProblems.CHSH.CenteredGram

/-! # Lifting Alice's changes of frame through arbitrary partner operations -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Centered

open scoped RealInnerProductSpace
namespace Bundle

variable {A T : Type*} [Fintype A] [Fintype T]

abbrev Plane (A T : Type*) := Bundle A (Space T)

def col (v : Plane A T) (t : T) : Space A :=
  WithLp.toLp 2 fun a => v a t

omit [Fintype T] [Fintype A] in
theorem col_ext {v w : Plane A T} (h : ∀ t, col v t = col w t) : v = w :=
  PiLp.ext fun a => PiLp.ext fun t => congrArg (fun p : Space A => p a) (h t)

theorem inner_col (v w : Plane A T) :
    ⟪v, w⟫ = ∑ t, ⟪col v t, col w t⟫ := by
  simp only [col, PiLp.inner_apply]
  exact sum_comm

abbrev Rotation (A : Type*) [Fintype A] := Space A ≃ₗᵢ[ℝ] Space A

def lift (U : Rotation A) : Plane A T →ₗ[ℝ] Plane A T where
  toFun v := WithLp.toLp 2 fun a => WithLp.toLp 2 fun t => U (col v t) a
  map_add' v w := col_ext fun t => U.map_add (col v t) (col w t)
  map_smul' c v := col_ext fun t => U.map_smul c (col v t)

omit [Fintype T] in
theorem col_lift (U : Rotation A) (v : Plane A T) (t : T) :
    col (lift U v) t = U (col v t) := rfl

omit [Fintype T] in
theorem cancel (U : Rotation A) (v : Plane A T) :
    lift U.symm (lift U v) = v := col_ext fun t => U.symm_apply_apply (col v t)

theorem preserve (U : Rotation A) (v w : Plane A T) :
    ⟪lift U v, lift U w⟫ = ⟪v, w⟫ := by
  rw [inner_col, inner_col]
  exact sum_congr rfl fun _ _ => U.inner_map_map _ _

variable [DecidableEq A]

theorem expand (v : Space A) :
    ∑ a, v a • EuclideanSpace.single a (1 : ℝ) = v := by
  apply PiLp.ext
  intro b
  simp [WithLp.ofLp_sum, Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]

omit [Fintype T] in
theorem lift_sum (U : Rotation A) (v : Plane A T) (a : A) :
    lift U v a = ∑ b, U (EuclideanSpace.single b 1) a • v b := by
  refine PiLp.ext fun t => ?_
  change U (col v t) a = _
  have hz := congrArg (fun x : Space A => U x a) (expand (col v t))
  simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    smul_eq_mul] at hz ⊢
  rw [← hz]
  exact sum_congr rfl fun i _ => mul_comm _ _

omit [DecidableEq A] in
theorem lift_comm (U : Rotation A) (L : Space T →ₗ[ℝ] Space T) (v : Plane A T) :
    lift U (act (fun _ => L) v) = act (fun _ => L) (lift U v) := by
  classical
  apply PiLp.ext
  intro a
  simp only [act_apply, lift_sum, map_sum, map_smul]

end Bundle

end CHSH.Centered
