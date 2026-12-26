module
public import LeanSmallProblems.BlackHoles.RotationFloorInverse

/-! # Contraction in a small-drop block
Angles θ encode the square - root height ratio cos θ. For all θ ≤ h
the invariant interval is [cos (h²),1]. See notes/rotation-rate.md.
-/

@[expose] public section
noncomputable section
namespace RotationFloorScale
open Real Set

theorem lowerSine {x : ℝ} (p : 0 ≤ x) (u : x ≤ 1) :
    5 / 6 * x ≤ sin x := by
  have k : x ^ 2 ≤ 1 := by nlinarith
  nlinarith only [sin_ge_sub_cube p, mul_le_mul_of_nonneg_left k p]

/-- The decisive trigonometric inequality for invariance. -/
theorem cone {θ h : ℝ} (p : 0 ≤ θ) (u : θ ≤ h) (small : h ≤ 1 / 2) :
    cos (sin θ + h ^ 2) ≤ cos θ * cos (h ^ 2) := by
  have a := lowerSine p (by linarith)
  have b := lowerSine (show 0 ≤ sin θ by linarith) (sin_le_one _)
  have e := lowerSine (sq_nonneg h) (by nlinarith)
  have hi : cos (sin θ) - cos θ ≤ θ ^ 3 / 6 := by
    have k := (abs_le.mp (abs_cos_sub_cos_le (sin θ) θ)).2
    rw [abs_of_nonpos (sub_nonpos.mpr (sin_le p))] at k
    linarith [sin_ge_sub_cube p]
  have cp : 0 ≤ cos (h ^ 2) := by
    apply cos_nonneg_of_mem_Icc
    constructor <;> nlinarith [two_le_pi, sq_nonneg h]
  have d := mul_le_mul hi (cos_le_one (h ^ 2)) cp (by positivity)
  have t := mul_le_mul (show 25 / 36 * θ ≤ sin (sin θ) by linarith)
    e (by positivity) (by linarith)
  rw [cos_add]
  nlinarith only [d, t, mul_le_mul_of_nonneg_left (show θ ^ 2 ≤ h ^ 2 by nlinarith) p,
    pow_nonneg p 3]

/-- For active plateaus, the angle measured from saturation is
arccos y - α. -/
theorem invariant {θ h α y : ℝ} (p : 0 ≤ θ) (u : θ ≤ h) (small : h ≤ 1 / 2)
    (width : sin θ ≤ α) (load : cos θ * cos (h ^ 2) ≤ y) :
    arccos y - α ≤ h ^ 2 := by
  have k := arccos_le_arccos ((cone p u small).trans load)
  have e := lowerSine p (by linarith)
  rw [arccos_cos (by nlinarith [sq_nonneg h]) (by nlinarith [two_le_pi, sin_le p])] at k
  linarith

/-- A marked step has θ ≥ h². Estimate the secant on the full
invariant interval, including the zero - angle endpoint. -/
theorem marked {α a b H : ℝ} (pa : 0 ≤ a) (ab : a ≤ b)
    (hb : b ≤ H) (small : H ≤ 1 / 4) (width : H / 2 ≤ α)
    (active : α + b ≤ π / 2) :
    cos a - cos b ≤ 4 / 5 * (cos (α + a) - cos (α + b)) := by
  have low : sin ((a + b) / 2) ≤ 4 / 5 * sin ((α + a + (α + b)) / 2) := by
    have s := lowerSine (show 0 ≤ (a + b) / 2 + H / 2 by linarith) (by linarith)
    have t := monotoneOn_sin
      (show (a + b) / 2 + H / 2 ∈ Icc (-(π / 2)) (π / 2) from
        ⟨by linarith [pi_pos], by linarith⟩)
      (show (α + a + (α + b)) / 2 ∈ Icc (-(π / 2)) (π / 2) from
        ⟨by linarith [pi_pos], by linarith⟩) (by linarith)
    linarith [sin_le (show 0 ≤ (a + b) / 2 by linarith)]
  have pos := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ (b - a) / 2 by linarith)
    (by linarith [two_le_pi])
  rw [cos_sub_cos, cos_sub_cos, show (α + a - (α + b)) / 2 = (a - b) / 2 by ring,
    show (a - b) / 2 = -((b - a) / 2) by ring, sin_neg]
  linarith only [mul_le_mul_of_nonneg_right low pos]

/-- The unit terminal range in a small block is actually of order h⁴. -/
theorem rangeBound {h q : ℝ} (p : 0 ≤ q) (hq : q ≤ h ^ 2)
    (small : h ^ 2 ≤ 1 / 4) : 1 - cos q ≤ h ^ 4 / 2 := by
  have k : cos (h ^ 2) ≤ cos q := antitoneOn_cos
    ⟨p, by linarith [two_le_pi]⟩ ⟨sq_nonneg h, by linarith [two_le_pi]⟩ hq
  nlinarith only [k, one_sub_sq_div_two_le_cos (x := h ^ 2)]

/-- An infimum over first passages can be restricted to terminal radii
in [0, 1]. The ramp is then r - Lipschitz, including at the endpoints. -/
theorem rampLip {ι : Type*} [Nonempty ι] {A R : ι → ℝ} {r x y : ℝ}
    (cost : ∀ i, 0 ≤ A i) (lo : ∀ i, 0 ≤ R i) (hi : ∀ i, R i ≤ r)
    (px : 0 ≤ x) (xy : x ≤ y) :
    (⨅ i, A i + R i * y) - (⨅ i, A i + R i * x) ≤ r * (y - x) := by
  have bdd : BddBelow (Set.range fun i => A i + R i * y) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact add_nonneg (cost i) (mul_nonneg (lo i) (px.trans xy))
  rw [sub_le_comm]
  apply le_ciInf
  intro i
  have t : (⨅ i, A i + R i * y) ≤ A i + R i * y := ciInf_le bdd i
  linarith only [t, mul_le_mul_of_nonneg_right (hi i) (sub_nonneg.mpr xy)]

/-- Discarding a flat segment can only enlarge a terminal increment. -/
theorem weak {α a b : ℝ} (width : 0 ≤ α) (pa : 0 ≤ a) (ab : a ≤ b)
    (active : α + b ≤ π / 2) :
    cos a - cos b ≤ cos (α + a) - cos (α + b) := by
  have low := monotoneOn_sin
    (show (a + b) / 2 ∈ Icc (-(π / 2)) (π / 2) from
      ⟨by linarith [pi_pos], by linarith⟩)
    (show (α + a + (α + b)) / 2 ∈ Icc (-(π / 2)) (π / 2) from
      ⟨by linarith [pi_pos], by linarith⟩) (by linarith)
  have pos := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ (b - a) / 2 by linarith)
    (by linarith [pi_pos])
  rw [cos_sub_cos, cos_sub_cos, show (α + a - (α + b)) / 2 = (a - b) / 2 by ring,
    show (a - b) / 2 = -((b - a) / 2) by ring, sin_neg]
  linarith only [mul_le_mul_of_nonneg_right low pos]

end RotationFloorScale
