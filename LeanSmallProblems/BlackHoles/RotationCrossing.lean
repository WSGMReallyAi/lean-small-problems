module
public import LeanSmallProblems.BlackHoles.RotationSchur
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Module.Normalize

/-! # Definite crossing and angular stationarity of a reduced variational problem -/
@[expose] public section
noncomputable section
namespace RotationCrossing
open scoped RealInnerProductSpace
open RotationSchur NormedSpace Metric Filter Topology
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Derivative in the coupling, holding the kernel variation fixed. -/
theorem crossing (G : E →L[ℝ] F) (C : E →L[ℝ] E) {s : ℝ} (hs : 0 < s)
    {u : E} (hu : u ≠ 0) (he : (s ^ 2) • schur G C u = u) :
    2 * ⟪G u, -(s • G u)⟫ + 2 * s * ⟪C u, u⟫ = -(2 / s) * ‖u‖ ^ 2 ∧
    -(2 / s) * ‖u‖ ^ 2 < 0 := by
  constructor
  · have ht := congrArg (fun v => ⟪v, u⟫) he
    simp only [real_inner_smul_left, schur, sub_apply,
      ContinuousLinearMap.comp_apply, inner_sub_left,
      ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq] at ht
    rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    linarith
  · exact mul_neg_of_neg_of_pos (by exact neg_neg_of_pos (by positivity))
      (pow_pos (norm_pos_iff.mpr hu) _)

/-- (s,b) are the coupling and the scaled radial amplitude. The lower
left entry can be arbitrary, including a higher variation of the action. -/
theorem radial_det {s : ℝ} (hs : 0 < s) (a : ℝ) :
    0 < (-2 / s) * (-2 / s) - 0 * a := by
  rw [zero_mul, sub_zero, ← sq]
  exact sq_pos_of_ne_zero (by positivity)

/-- Chain rule after imposing the two scalar stationarity equations. -/
theorem envelope (s' r' A B t v : ℝ) (hr : A = 0) (hs : B = 0) :
    s' * B + r' * A + t * v = t * v := by simp [hr, hs]

omit [CompleteSpace E] in
/-- A scale-invariant reduced action and its derivative at unit vectors.
The gradient is with respect to the original kernel variable. -/
theorem direction [FiniteDimensional ℝ E] [Nontrivial E]
    (f r : E → ℝ) (g : E → E →L[ℝ] ℝ)
    (hf : ContinuousOn f (sphere 0 1)) (hn : ∀ x ≠ 0, f (normalize x) = f x)
    (hr : ∀ x ∈ sphere (0 : E) 1, 0 < r x)
    (hd : ∀ x ∈ sphere (0 : E) 1, HasFDerivAt f (r x • g x) x) :
    ∃ x ∈ sphere (0 : E) 1, g x = 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hm (y : E) (hy : y ≠ 0) : normalize y ∈ sphere (0 : E) 1 := by
    rw [mem_sphere, dist_zero_right, norm_normalize hy]
  obtain ⟨x, hx, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
    ⟨normalize v, hm v hv⟩ hf
  have hx0 : x ≠ 0 := by
    have := mem_sphere.mp hx
    rintro rfl
    simp at this
  have hloc : IsLocalMax f x := by
    filter_upwards [eventually_ne_nhds hx0] with y hy
    exact (hn y hy).symm.trans_le (hmax (hm y hy))
  exact ⟨x, hx, (smul_eq_zero.mp (hloc.hasFDerivAt_eq_zero (hd x hx))).resolve_left
    (hr x hx).ne'⟩

end RotationCrossing
