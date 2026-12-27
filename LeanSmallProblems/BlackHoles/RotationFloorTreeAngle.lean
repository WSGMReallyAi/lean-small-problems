module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

/-! # Transfer along the ancestral path of a tree of plateaus
The scalar coordinate here is half the scalar distance. On a plateau both
angles increase at unit speed. A completed left subtree is treated as one
short interval, regardless of how many plateaus it contains.
-/
@[expose] public section
noncomputable section
namespace RotationFloorTreeAngle
open Real Set

theorem halfSine {x : ℝ} (px : 0 ≤ x) (ux : x ≤ π / 2) :
    x / 2 ≤ sin x := by
  have h : (1 : ℝ) / 2 ≤ 2 / π := by
    rw [le_div_iff₀ pi_pos]
    linarith [pi_le_four]
  linarith [mul_le_sin px ux, mul_le_mul_of_nonneg_right h px]

/-- Exact fraction of the gap retained on returning through a plateau
of half-width L. -/
theorem fraction {u v L : ℝ} (pu : 0 ≤ u) (uv : u < v)
    (pl : 0 ≤ L) (edge : L + v ≤ π / 2) :
    (cos u - cos v) / (cos (L + u) - cos (L + v)) =
      sin ((u + v) / 2) / sin (L + (u + v) / 2) := by
  have q : 0 < cos (L + u) - cos (L + v) := by
    exact sub_pos.mpr (strictAntiOn_cos
      ⟨by linarith, by linarith [pi_pos]⟩ ⟨by linarith, by linarith [pi_pos]⟩
      (by linarith))
  have s : 0 < sin (L + (u + v) / 2) :=
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  rw [div_eq_div_iff q.ne' s.ne', cos_sub_cos, cos_sub_cos,
    show (L + u - (L + v)) / 2 = (u - v) / 2 by ring,
    show (L + u + (L + v)) / 2 = L + (u + v) / 2 by ring]
  ring

/-- The later orbit alone supplies the incoming-angle lower bound. -/
theorem retain {u v L β : ℝ} (pu : 0 ≤ u) (uv : u < v)
    (pl : 0 ≤ L) (edge : L + v ≤ π / 2) (pb : 0 ≤ β)
    (ub : β ≤ 1) (entry : β * L / 2 ≤ v) :
    β / 10 ≤ (cos u - cos v) / (cos (L + u) - cos (L + v)) := by
  have p : 0 < L + (u + v) / 2 := by linarith
  have s := sin_pos_of_pos_of_lt_pi p (by linarith [pi_pos])
  rw [fraction pu uv pl edge, le_div_iff₀ s]
  have low := halfSine (show 0 ≤ (u + v) / 2 by linarith) (by linarith)
  nlinarith only [low, pu, entry,
    mul_le_mul_of_nonneg_left (sin_le p.le) pb,
    mul_le_mul_of_nonneg_right ub (show 0 ≤ u + v by linarith)]

/-- Local gap at the start of the target plateau. -/
theorem localGap {v β z : ℝ} (pv : 0 ≤ v) (uv : v ≤ π / 2)
    (pb : 0 ≤ β) (pz : 0 ≤ z) (entry : β * z / 2 ≤ v) :
    β ^ 2 * z ^ 2 / 32 ≤ 1 - cos v := by
  have s : β * z / 4 ≤ sin v := by linarith [halfSine pv uv]
  nlinarith only [pow_le_pow_left₀ (by positivity) s 2, sin_sq_add_cos_sq v,
    sq_nonneg (1 - cos v)]

/-- The right child's drop is a times its parent's drop. Its angle is at
least a² √a z / 2, where z is the square root of the parent drop. -/
theorem leftWidth {z L A a : ℝ} (scale : a = 1 / 1000000) (pz : 0 ≤ z)
    (width : L ≤ 2 * a ^ 3 * z) (angle : a ^ 2 * (z / 1000) / 2 ≤ A) :
    16 * L ≤ A := by
  rw [scale] at width angle
  linarith

/-- Backwards angular comparison for a nonincreasing potential. -/
theorem backward {A v : ℝ → ℝ} {l r : ℝ} (lr : l < r)
    (ca : ContinuousOn A (Icc l r))
    (da : ∀ x ∈ Ioo l r, HasDerivAt A (v x) x)
    (speed : ∀ x ∈ Ioo l r, v x ≤ 1) :
    A r ≤ A l + (r - l) := by
  obtain ⟨x, hx, h⟩ := exists_hasDerivAt_eq_slope A v lr ca da
  have b := speed x hx
  rw [h, div_le_iff₀ (sub_pos.mpr lr)] at b
  linarith

/-- An entire completed subtree, or a sufficiently short ramp, loses
less than one unit of logarithmic gap. -/
theorem shortInterval {A v D d : ℝ → ℝ} {l r : ℝ} (lr : l < r)
    (ca : ContinuousOn A (Icc l r))
    (da : ∀ x ∈ Ioo l r, HasDerivAt A (v x) x)
    (speed : ∀ x ∈ Ioo l r, v x ≤ 1) (edge : ∀ x ∈ Ioo l r, A x ≤ π / 2)
    (cd : ContinuousOn D (Icc l r)) (pd : ∀ x ∈ Icc l r, 0 < D x)
    (dd : ∀ x ∈ Ioo l r, HasDerivAt D (d x) x)
    (loss : ∀ x ∈ Ioo l r, d x / D x ≤ 2 / sin (A x))
    (width : 16 * (r - l) ≤ A r) :
    D r * exp (-1) ≤ D l := by
  obtain ⟨x, hx, h⟩ := exists_hasDerivAt_eq_slope
    (fun t => log (D t)) (fun t => d t / D t) lr
    (cd.log (fun t ht => (pd t ht).ne'))
    (fun t ht => (dd t ht).log (pd t (Ioo_subset_Icc_self ht)).ne')
  have aa := backward hx.2 (ca.mono (Icc_subset_Icc_left hx.1.le))
    (fun t ht => da t (Ioo_subset_Ioo_left hx.1.le ht))
    (fun t ht => speed t (Ioo_subset_Ioo_left hx.1.le ht))
  have ll := halfSine (show 0 ≤ A x by linarith [hx.1]) (edge x hx)
  have ps : 0 < sin (A x) := by linarith [hx.1]
  have b := loss x hx
  rw [h, div_le_iff₀ (sub_pos.mpr lr)] at b
  have c : 2 / sin (A x) * (r - l) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ps]
    linarith [hx.1]
  have pr := pd r (right_mem_Icc.mpr lr.le)
  apply (log_le_log_iff (mul_pos pr (exp_pos _)) (pd l (left_mem_Icc.mpr lr.le))).mp
  rw [log_mul pr.ne' (exp_pos _).ne', log_exp]
  linarith

end RotationFloorTreeAngle
