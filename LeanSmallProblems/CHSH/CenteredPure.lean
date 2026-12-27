module
public import LeanSmallProblems.CHSH.CenteredFrames

/-! # An explicit rank-one readout and a letter measurement on arbitrary finite coordinates -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Centered

open scoped RealInnerProductSpace

namespace Pure
variable {T J : Type*} [Fintype T] [Fintype J] [DecidableEq J]

def axis (v : Space T) : Space T →ₗ[ℝ] Space T where
  toFun x := ⟪v, x⟫ • v
  map_add' x y := by rw [inner_add_right, add_smul]
  map_smul' c x := by rw [real_inner_smul_right, mul_smul]; rfl

def select (lab : T → J) (j : J) : Space T →ₗ[ℝ] Space T :=
  Bundle.act fun t => if lab t = j then LinearMap.id else 0

omit [Fintype T] [Fintype J] in
theorem select_apply (lab : T → J) (j : J) (x : Space T) (t : T) :
    select lab j x t = if lab t = j then x t else 0 := by
  rw [select, Bundle.act_apply]
  split <;> rfl

omit [Fintype J] [DecidableEq J] in
theorem axis_apply (v x : Space T) : axis v x = ⟪v, x⟫ • v := rfl

def probe (v : Space T) (hv : ⟪v, v⟫ = 1) (lab : T → J) : Probe J (Space T) where
  P := axis v
  Q := select lab
  idem x := by simp only [axis_apply, real_inner_smul_right, hv, mul_one]
  symm x y := by
    rw [axis_apply, axis_apply, real_inner_smul_left, real_inner_smul_right, real_inner_comm x]
    ring
  idemQ j x := by
    refine PiLp.ext fun t => ?_
    simp only [select_apply]
    split <;> rfl
  symmQ j x y := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine sum_congr rfl fun t _ => ?_
    simp only [select_apply]
    split <;> simp
  total x := by
    refine PiLp.ext fun t => ?_
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp [select_apply]

variable (v : Space T) (hv : ⟪v, v⟫ = 1) (lab : T → J)

theorem plus (x : Space T) : ((probe v hv lab).read x).u = ⟪v, x⟫ ^ 2 := by
  change ‖axis v x‖ ^ 2 = _
  rw [axis_apply, ← real_inner_self_eq_norm_sq, real_inner_smul_left,
    real_inner_smul_right, hv]
  ring

theorem weight (x : Space T) (j : J) :
    ((probe v hv lab).read x).w j = ∑ t, if lab t = j then (x t) ^ 2 else 0 := by
  change ‖select lab j x‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  refine sum_congr rfl fun t _ => ?_
  simp only [select_apply, Real.inner_apply]
  split <;> ring

theorem entry (x : Space T) (j : J) :
    ((probe v hv lab).read x).z j =
      ∑ t, if lab t = j then x t * (⟪v, x⟫ * v t) else 0 := by
  change ⟪select lab j x, select lab j (axis v x)⟫ = _
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun t _ => ?_
  simp only [select_apply, Real.inner_apply, axis_apply, PiLp.smul_apply, smul_eq_mul]
  split <;> ring

end Pure

end CHSH.Centered
