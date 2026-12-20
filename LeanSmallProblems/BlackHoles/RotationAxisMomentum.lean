module
public import LeanSmallProblems.BlackHoles.RotationAxisSpread

/-! # Normalized velocities and the center momentum of an axis geodesic -/
@[expose] public section
noncomputable section
namespace RotationAxisMomentum
open scoped RealInnerProductSpace

theorem transport {u z : ℝ → ℝ} {t l : ℝ} (hu : HasDerivAt u l t)
    (hz : HasDerivAt z (2 * l * z t) t) :
    HasDerivAt (fun x => Real.exp (-2 * u x) * z x) 0 t := by
  have h := ((hu.const_mul (-2)).exp).mul hz
  convert h using 1
  ring

theorem noether (a b p q z : ℝ) :
    ((a * p + 2 * z * q) - a * p = 2 * z * q) ∧
    ((b * q - 2 * z * p) - b * q = -2 * z * p) := by
  constructor <;> ring

theorem exchange (a b p q z : ℝ) :
    2 * p * (a * p + 2 * z * q) + 2 * q * (b * q - 2 * z * p) =
    2 * (a * p ^ 2 + b * q ^ 2) := by ring

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem energy (a : ι → V) (p : ι → ℝ) (v e : V) (z : ℝ) :
    2 * ⟪v, -(∑ i, (p i ^ 2) • a i) - (2 * z ^ 2) • e⟫ +
      (∑ i, 2 * (⟪v, a i⟫ * p i ^ 2)) + 2 * z * (2 * ⟪v, e⟫ * z) = 0 := by
  simp only [inner_sub_right, inner_neg_right, inner_sum, real_inner_smul_right,
    ← Finset.mul_sum]
  simp_rw [mul_comm (p _ ^ 2)]
  ring

/-- Cancellation for all projected slow components, with the remaining forces
recorded separately as b and f. -/
theorem slow (a : ι → V) (p f : ι → ℝ) (v b : V) :
    2 * ⟪v, b - ∑ i, (p i ^ 2) • a i⟫ +
      (∑ i, 2 * p i * (⟪v, a i⟫ * p i + f i)) =
      2 * ⟪v, b⟫ + ∑ i, 2 * p i * f i := by
  simp only [inner_sub_right, inner_sum, real_inner_smul_right, mul_sub, Finset.mul_sum]
  have h : ∑ i, 2 * p i * (⟪v, a i⟫ * p i + f i) =
      ∑ i, (2 * (p i ^ 2 * ⟪v, a i⟫) + 2 * p i * f i) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h, Finset.sum_add_distrib]
  ring

theorem pole {s : ℝ} (hs : 0 ≤ s) :
    0 < (s - 1) / (1 + s) ↔ 1 < s := by
  rw [lt_div_iff₀ (by positivity : 0 < 1 + s)]
  constructor <;> intro h <;> linarith

theorem pure {l d t s : ℝ} (hu : l ^ 2 + d ^ 2 = 1) (ht : t ^ 2 + s ^ 2 = 1) :
    (-l * t) ^ 2 + d ^ 2 + (l * s) ^ 2 = 1 ∧
    -l * (2 * l * s ^ 2) = -2 * (l * s) ^ 2 ∧
    l * (-2 * l * t * s) = 2 * (-l * t) * (l * s) := by
  refine ⟨?_, by ring, by ring⟩
  linear_combination hu + l ^ 2 * ht

end RotationAxisMomentum
