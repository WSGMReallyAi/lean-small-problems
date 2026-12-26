module
public import LeanSmallProblems.BlackHoles.RotationFloorStair
public import Mathlib.Tactic

/-! # Terminal slopes in the zero-parameter profile
T is the independent variable. The normalized speeds are w and q.
See notes/rotation-arrival.md.
-/
@[expose] public section
noncomputable section
namespace RotationFloorTangent
open Set Filter RotationFloorStair

theorem curvatureSign {q w v g a : ℝ} (pq : 0 < q) (lw : 1 ≤ w)
    (nv : v ≤ -(1 / 32)) (small : g ≤ 1 / 64)
    (eq : 2 * q * a = -q ^ 2 / 2 + g + (w - 2 * v) * v) :
    a < 0 := by
  by_contra! h
  nlinarith [mul_nonneg pq.le h, mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr lw) (show v ≤ 0 by linarith)]

/-- The curvature identity follows by differentiating 2q q' = wq + F'. -/
theorem curvature {q w v g : ℝ → ℝ} {x a h : ℝ}
    (dq : HasDerivAt q (v x) x) (dw : HasDerivAt w (-q x / 2) x)
    (dv : HasDerivAt v a x) (dg : HasDerivAt g h x)
    (eq : (fun s => 2 * q s * v s) =ᶠ[nhds x] fun s => w s * q s + g s) :
    2 * q x * a = -q x ^ 2 / 2 + h + (w x - 2 * v x) * v x := by
  have left := (dq.const_mul 2).mul dv
  have right := (dw.mul dq).add dg
  have k := left.unique (right.congr_of_eventuallyEq eq)
  linarith

/-- A downward crossing by the slope cannot persist up to a flat end. -/
theorem slopeBound {q v a : ℝ → ℝ} {l e : ℝ} (_le : l < e)
    (cq : ContinuousOn q (Icc l e)) (zero : q e = 0)
    (dq : ∀ x ∈ Ioo l e, HasDerivAt q (v x) x)
    (dv : ∀ x ∈ Ioo l e, HasDerivAt v (a x) x)
    (neg : ∀ x ∈ Ioo l e, v x ≤ -(1 / 32) → a x < 0)
    (flat : ∀ x ∈ Ioo l e, q x < (e - x) / 32) :
    ∀ x ∈ Ioo l e, -(1 / 32) < v x := by
  intro x hx
  by_contra! low
  have bound : ∀ t ∈ Ioo x e, v t ≤ -(1 / 32) := by
    intro t ht
    have sub : Icc x t ⊆ Ioo l e := Icc_subset_Ioo hx.1 ht.2
    have d := fun y hy => (dv y (sub hy)).const_sub (-(1 / 32))
    apply sub_nonneg.mp
    refine noDown (f := fun y => -(1 / 32) - v y) ht.1.le
      (fun y hy => (d y hy).continuousAt.continuousWithinAt) (sub_nonneg.mpr low) ?_
    intro y hy eq
    have m := Ico_subset_Icc_self hy
    exact ⟨_, neg_pos.mpr (neg y (sub m) (by linarith)), d y m⟩
  obtain ⟨y, hy, eq⟩ := exists_hasDerivAt_eq_slope q v hx.2
    (cq.mono (Icc_subset_Icc hx.1.le le_rfl))
    (fun t ht => dq t ⟨hx.1.trans ht.1, ht.2⟩)
  have b := bound y hy
  rw [eq, zero, div_le_iff₀ (sub_pos.mpr hx.2)] at b
  linarith [flat x hx]

theorem smallRatio {q F r ε : ℝ} (h : q ^ 2 ≤ F - 1)
    (small : F - 1 ≤ ε ^ 2 * r ^ 2) (p : 0 ≤ r) (pe : 0 ≤ ε) :
    q ≤ ε * r := by
  nlinarith [mul_nonneg pe p, mul_pow ε r 2]

end RotationFloorTangent
