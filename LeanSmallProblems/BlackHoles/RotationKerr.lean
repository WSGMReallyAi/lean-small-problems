module
public import LeanSmallProblems.BlackHoles.RotationBalance

/-! # Algebraic substitution of the Kerr–Newman profiles

All identities below are after clearing denominators. Q denotes total
electric charge **squared**. See notes/rotation-coupling.md for the
derivatives and the reduction of each equation to these polynomials.
-/
@[expose] public section
noncomputable section
namespace RotationKerr

variable (M a Q R y : ℝ)
local notation "K" => (R ^ 2 + a ^ 2)
local notation "S" => (1 - y ^ 2)
local notation "P" => (2 * M * R - Q)
local notation "F" => (K - P)
local notation "Z" => (R ^ 2 + a ^ 2 * y ^ 2)
local notation "D" => (K ^ 2 - a ^ 2 * F * S)
local notation "DR" => (4 * R * K - 2 * a ^ 2 * (R - M) * S)
local notation "DY" => (2 * a ^ 2 * F * y)
local notation "U" => (R ^ 2 - a ^ 2 * y ^ 2)
local notation "E" => (K * U)
local notation "B" => (-2 * a * R * y * K)
local notation "C" => (-2 * a ^ 2 * R * y)
local notation "G" => (-a * U)
local notation "H" => (-2 * a ^ 3 * P * y)
local notation "N" => (a * (P * DR - 2 * M * D))

theorem metric : D = K * Z + a ^ 2 * S * P := by ring

/-- Temporal potential R/Z, first radial and then angular equation. -/
theorem electric :
    -U * D - a * P * S * G = -E * Z ∧
    C * D - a * P * B = F * C * Z := by
  constructor <;> ring

/-- Dual temporal potential -a y/Z. -/
theorem magnetic :
    2 * a * R * y * D + a * P * S * C = -B * Z ∧
    G * D + a * P * E = F * G * Z := by
  constructor <;> ring

/-- The radial component of the twist potential, multiplied by Z³. -/
theorem radial_twist :
    2 * a ^ 3 * y * (-(2 * M * R) * Z + Q * (Z - 4 * R ^ 2)) -
      4 * Q * a * R * C = H * Z := by ring

/-- The polar component of the twist potential, multiplied by Z³. -/
theorem polar_twist :
    6 * M * a * Z ^ 3 +
      S * (2 * a ^ 3 * (M * Z + Q * R) * Z -
        4 * a ^ 5 * y ^ 2 * (M * Z + 2 * Q * R)) -
      8 * a ^ 3 * y ^ 2 * (M * Z + Q * R) * Z -
      4 * Q * a * R * E = N * Z := by ring

theorem energies :
    E ^ 2 + B ^ 2 = K ^ 2 * Z ^ 2 ∧
    C ^ 2 + G ^ 2 = a ^ 2 * Z ^ 2 := by
  constructor <;> ring

/-- Numerator of ∂R(Δ ∂R log f) + ∂y(S ∂y log f) over f². -/
def logNum (Δ Δ' s y f fr frr fy fyy : ℝ) :=
  f * (Δ' * fr + Δ * frr - 2 * y * fy + s * fyy) - Δ * fr ^ 2 - s * fy ^ 2

set_option maxHeartbeats 2400000 in
-- Normalizing the full gravitational numerator expands both squared metric factors.
/-- The gravitational equation, multiplied by D² Z². -/
theorem gravity :
    logNum F (2 * (R - M)) S y D DR (4 * K + 8 * R ^ 2 - 2 * a ^ 2 * S)
      DY (2 * a ^ 2 * F) * Z ^ 2 -
    logNum F (2 * (R - M)) S y Z (2 * R) 2 (2 * a ^ 2 * y) (2 * a ^ 2) * D ^ 2 -
    2 * D ^ 2 * Z ^ 2 +
    2 * Q * (K ^ 2 + S * F * a ^ 2) * D * Z + S * (S * F * H ^ 2 + N ^ 2) = 0 := by
  unfold logNum
  ring

end RotationKerr
