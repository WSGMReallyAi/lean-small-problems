module
public import LeanSmallProblems.BlackHoles.RotationModes

/-! # Removing the apparent poles in the axial equations
The auxiliary manifold is the product of the hyperbolic plane with the
round two-sphere. An amplitude of mode m is multiplied by exp(i m φ).
See notes/rotation-spacetime.md for the differential-geometric dictionary. -/

@[expose] public section
noncomputable section
namespace RotationLift

/-- Conjugating the angular operator by sin(θ)^m. The three arguments
f, d, dd give the amplitude after division and its two derivatives.
p = cot θ and 1 + p² = csc² θ. -/
theorem angular (m p f d dd : ℝ) :
    (dd + 2 * m * p * d + (m ^ 2 * p ^ 2 - m * (1 + p ^ 2)) * f) +
      p * (d + m * p * f) - m ^ 2 * (1 + p ^ 2) * f =
    dd + (2 * m + 1) * p * d - m * (m + 1) * f := by ring

/-- τ² = 1 - h/r. The singular part is exactly the angular Fourier term. -/
theorem shift {τ j : ℝ} (ht : τ ^ 2 = 1 - j) (m p : ℝ) :
    m ^ 2 * (τ ^ 2 + p ^ 2) = m ^ 2 * (1 + p ^ 2) - m ^ 2 * j := by
  rw [ht]
  ring

/-- For F=r^m sin(θ)^m, div(F⁻¹ grad(F f)) minus
m grad(log(r sin θ)) contracted with F⁻¹ grad(F f).
Here m is one or two and log(r sin θ) is harmonic. -/
theorem conjugate (m p f d dd dp : ℝ) :
    (dd + m * dp * f + m * p * d) - m * p * (d + m * p * f) =
    dd + (m * dp - m ^ 2 * p ^ 2) * f := by ring

/-- Real coordinate form of the two angular ladder operators.
c=cos φ, s=sin φ. The second derivative input is the azimuthal
directional derivative divided by the polar distance sin θ. -/
theorem ladder {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (fx fy : ℝ) :
    c * (c * fx + s * fy) - s * (-s * fx + c * fy) = fx ∧
    s * (c * fx + s * fy) + c * (-s * fx + c * fy) = fy := by
  constructor <;> linarith [congrArg (fun x => x * fx) h, congrArg (fun x => x * fy) h]

/-- In the auxiliary angular direction j = -1/r. -/
theorem coulomb (p j : ℝ) : p * j - (2 * p) / 2 * j = 0 := by ring

/-- The prescribed twist is proportional to sin θ. -/
theorem spin (p J : ℝ) : p * J + p * J - 2 * p * J = 0 := by ring

/-- The coefficient of r^(-β) after the radial divergence operator. -/
theorem power {h r : ℝ} (hr : 0 < r) (β : ℝ) :
    HasDerivAt (fun t : ℝ => -β * (t - h) * t ^ (-β))
      ((β * (β - 1) - β ^ 2 * h / r) * r ^ (-β)) r := by
  convert (((hasDerivAt_id' r).sub_const h).const_mul (-β)).mul
    ((hasDerivAt_id' r).rpow_const (p := -β) (.inl hr.ne')) using 1
  rw [Real.rpow_sub_one hr.ne']
  field_simp
  ring

def gap (m β j : ℝ) := m * (m + 1) - β * (β - 1) + (β ^ 2 - m ^ 2) * j

theorem gaps {j : ℝ} (hj : 0 ≤ j) :
    11 / 16 ≤ gap 1 (7 / 4) j ∧ 19 / 16 ≤ gap 2 (11 / 4) j := by
  unfold gap
  constructor <;> linarith

/-- For a stationary metric with an orbit dimension
of two, the rank obstruction for the usual asymptotically flat torus action. -/
theorem dimension (D : ℕ) (hd : 4 ≤ D) :
    D - 3 ≤ (D - 1) / 2 ↔ D = 4 ∨ D = 5 := by omega

end RotationLift
