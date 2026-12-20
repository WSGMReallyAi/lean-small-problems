module
public import LeanSmallProblems.BlackHoles.RotationModes

/-! # Weyl quadratures where the horizon meets the rotation axis
a=sinh(s), b=sin(θ), c=cos(θ), d=cosh(s). R and I below are the
regularized mixed and diagonal stress differences. -/
@[expose] public section
noncomputable section
namespace RotationCorner

variable {a b c d R I U V K : ℝ}

def Grad (a b c d R I U V : ℝ) : Prop :=
  a * c * U + d * b * V = a * R ∧ d * b * U - a * c * V = a * I

theorem determinant (hc : b ^ 2 + c ^ 2 = 1) (hd : d ^ 2 - a ^ 2 = 1) :
    (a * c) ^ 2 + (d * b) ^ 2 = a ^ 2 + b ^ 2 := by
  linarith [congrArg (fun t => t * a ^ 2) hc, congrArg (fun t => t * b ^ 2) hd]

theorem norm_identity (hc : b ^ 2 + c ^ 2 = 1) (hd : d ^ 2 - a ^ 2 = 1)
    (h : Grad a b c d R I U V) :
    (a ^ 2 + b ^ 2) * (U ^ 2 + V ^ 2) = a ^ 2 * (R ^ 2 + I ^ 2) := by
  rw [← determinant hc hd]
  linarith [congrArg (fun t => t ^ 2) h.1, congrArg (fun t => t ^ 2) h.2]

/-- Direction-independent control at both corners. No uniform lower
bound on the singular denominator a²+b² is needed. -/
theorem corner (hc : b ^ 2 + c ^ 2 = 1) (hd : d ^ 2 - a ^ 2 = 1)
    (h : Grad a b c d R I U V) (hp : 0 < a ^ 2 + b ^ 2)
    (hR : R ^ 2 ≤ K ^ 2 * a ^ 2) (hI : I ^ 2 ≤ K ^ 2 * b ^ 2) :
    U ^ 2 + V ^ 2 ≤ K ^ 2 * a ^ 2 := by
  apply le_of_mul_le_mul_left _ hp
  rw [norm_identity hc hd h]
  linarith [mul_le_mul_of_nonneg_left (add_le_add hR hI) (sq_nonneg a)]

theorem horizon (hb : b ≠ 0) (hd : d ≠ 0) (h : Grad 0 b c d R I U V) :
    U = 0 ∧ V = 0 := by
  have h1 : d * b * V = 0 := by simpa using h.1
  have h2 : d * b * U = 0 := by simpa using h.2
  exact ⟨(mul_eq_zero.mp h2).resolve_left (mul_ne_zero hd hb),
    (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hd hb)⟩

theorem axis (ha : a ≠ 0) (hc : c ≠ 0) (x : ℝ)
    (h : Grad a 0 c d (c * x) 0 U V) : U = x ∧ V = 0 := by
  have hh : a * c ≠ 0 := mul_ne_zero ha hc
  constructor
  · exact mul_left_cancel₀ hh (by linarith [h.1])
  · apply (mul_eq_zero.mp (show a * c * V = 0 by linarith [h.2])).resolve_left hh

/-- In r,y the Hodge operator sends dr to √(Δ/S) dy.
After canceling the axis factors Qr=S²H, Qy=SN, dW is free of poles. -/
theorem quadrature {L u v : ℝ} (hl : 0 < L) (hu : 0 < u) (hv : 0 < v)
    (H N E cr k : ℝ) :
    let X := v ^ 2 * L
    let ρ := u * v
    (-(ρ / X ^ 2)) * (v / u) * (v ^ 2 * N) = -N / L ^ 2 ∧
    ρ / X ^ 2 * (u / v) * ((v ^ 2) ^ 2 * H) = u ^ 2 * H / L ^ 2 ∧
    -(ρ / X) * (v / u) * k * E = -(k * E) / L ∧
    ρ / X * (u / v) * k * (v ^ 2 * cr) = u ^ 2 * k * cr / L := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp

/-- The compatibility condition for the electric potential is precisely
the dual Maxwell divergence row once the angular shift has been integrated. -/
theorem electric_closed {wr wy pr py J H N L Δ div : ℝ}
    (h1 : wr = -N / L ^ 2) (h2 : wy = Δ * H / L ^ 2)
    (h3 : div = (py * N + Δ * pr * H) / L ^ 2) :
    wr * py + J - (wy * pr + J) + div = 0 := by
  rw [h1, h2, h3]
  ring

end RotationCorner
