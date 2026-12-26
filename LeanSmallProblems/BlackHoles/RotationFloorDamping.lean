module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic

/-! # Attenuation between two scalar endpoints, without a flat interval
D = u - v is the difference of normalized radial speeds. S is their
combined loss. Only a bound on S at the end is needed.
-/
@[expose] public section
noncomputable section
namespace RotationFloorDamping
open Set

theorem shell {u v p q a : ℝ} (energy : u ^ 2 + p ^ 2 = v ^ 2 + q ^ 2)
    (large : 1 ≤ u + v) (order : a ≤ u - v) (pos : 0 ≤ a) :
    a ≤ (q - p) * (p + q) := by
  nlinarith [mul_le_mul_of_nonneg_right large (pos.trans order)]

theorem weighted {b s a H L : ℝ} (pa : 0 ≤ a) (ps : 0 < s)
    (h : a ≤ b * s) :
    2 * H * L * a ≤ H ^ 2 * b + L ^ 2 * a * s := by
  apply le_of_mul_le_mul_right _ ps
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg H),
    mul_nonneg pa (sq_nonneg (H - L * s))]

/-- A two-function mean value estimate. The velocities may approach zero
at the endpoint. -/
theorem contraction {D S b s : ℝ → ℝ} {L H : ℝ}
    (length : 0 < L) (cap : 0 < H) (start : 0 ≤ D 0) (cost : S L - S 0 ≤ H)
    (dcont : ContinuousOn D (Icc 0 L)) (scont : ContinuousOn S (Icc 0 L))
    (dD : ∀ x ∈ Ioo 0 L, HasDerivAt D (b x) x)
    (dS : ∀ x ∈ Ioo 0 L, HasDerivAt S (s x) x)
    (pos : ∀ x ∈ Ioo 0 L, 0 < s x)
    (diff : ∀ x ∈ Ioo 0 L, D 0 ≤ b x * s x) :
    D 0 * (H + L ^ 2) ≤ D L * H := by
  obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope
    (fun x => H ^ 2 * D x + L ^ 2 * D 0 * S x)
    (fun x => H ^ 2 * b x + L ^ 2 * D 0 * s x) length
    ((continuousOn_const.mul dcont).add (continuousOn_const.mul scont))
    (fun x hx => ((dD x hx).const_mul _).add ((dS x hx).const_mul _))
  have k := weighted (H := H) (L := L) start (pos x hx) (diff x hx)
  rw [e, le_div_iff₀ (by linarith : 0 < L - 0)] at k
  apply le_of_mul_le_mul_left _ cap
  nlinarith only [k, mul_le_mul_of_nonneg_left cost (mul_nonneg (sq_nonneg L) start)]

/-- A monotone potential bounds the scalar speed on the local branch.
The resulting displacement bound is automatic when the normalized
initial deficit x is small. -/
theorem distance {d x L v : ℝ} (pd : 0 < d) (small : 2 * x ≤ d)
    (speed : v ^ 2 ≤ 2 * d) (step : d - x ≤ L * v) :
    d / 8 ≤ L ^ 2 := by
  apply le_of_mul_le_mul_left _ pd
  have h : d / 2 ≤ L * v := by linarith
  nlinarith only [sq_le_sq' (by linarith : -(L * v) ≤ d / 2) h,
    mul_le_mul_of_nonneg_left speed (sq_nonneg L)]

/-- With L² ≥ c*d, an incoming deficit at most A stays at most A if
the new local loss is at most c*λ*d/8, where A = λ*t and d ≤ t. -/
theorem invariant {d t c η x y L : ℝ} (pd : 0 < d) (dt : d ≤ t)
    (pc : 0 < c) (uc : c ≤ 1) (pl : 0 < η) (ul : η ≤ 1)
    (bound : x ≤ c * η * d / 8)
    (dist : c * d ≤ L ^ 2)
    (attenuation : y * (2 * (d + η * t) + L ^ 2) ≤ η * t * (2 * (d + η * t))) :
    x + y ≤ η * t := by
  have pt := pd.trans_le dt
  have h : x * (2 * (d + η * t)) ≤ η * t / 2 * (c * d) := by
    have k : 2 * (d + η * t) ≤ 4 * t := by nlinarith
    nlinarith only [mul_le_mul bound k (by positivity) (by positivity)]
  have sm : x ≤ η * t / 2 := by
    nlinarith only [bound, mul_pos pl pt, mul_le_mul_of_nonneg_left dt pl.le,
      mul_le_mul_of_nonneg_right uc (show 0 ≤ η * d by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < 2 * (d + η * t) + L ^ 2 by positivity)
  nlinarith only [h, attenuation, mul_le_mul_of_nonneg_left dist
    (show 0 ≤ η * t / 2 by positivity), mul_le_mul_of_nonneg_right sm (sq_nonneg L)]

theorem marked {d A c x y L : ℝ} (pd : 0 < d) (mark : A ≤ d)
    (pc : 0 < c) (px : 0 ≤ x) (py : x ≤ y)
    (dist : c * d ≤ L ^ 2)
    (attenuation : x * (2 * (d + A) + L ^ 2) ≤ y * (2 * (d + A))) :
    x ≤ 4 / (4 + c) * y := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ pd
  nlinarith only [attenuation, mul_le_mul_of_nonneg_left dist px,
    mul_nonneg (sub_nonneg.mpr py) (sub_nonneg.mpr mark)]

end RotationFloorDamping
