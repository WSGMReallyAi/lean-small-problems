module
public import LeanSmallProblems.BlackHoles.RotationDecision
public import Mathlib.Tactic.FieldSimp

/-! # Mixed charge terms at the first resonance -/
@[expose] public section
namespace RotationMixedJet

/-- Variation of the scalar and electromagnetic terms at fixed kernel. -/
theorem direct (a b f g l z : ℝ) :
    2 * l * ((1 + z) * a * f - (1 + z) * b * g) +
      l ^ 2 * (((1 + z) * a) ^ 2 + ((1 + z) * b) ^ 2) / 2 =
    2 * l * (a * f - b * g) + l ^ 2 * (a ^ 2 + b ^ 2) / 2 +
      2 * z * (l * (a * f - b * g) + l ^ 2 * (a ^ 2 + b ^ 2) / 2) +
      z ^ 2 * l ^ 2 * (a ^ 2 + b ^ 2) / 2 := by ring

theorem mixed {e a b q : ℝ} (h : e + a + b / 2 = 0) :
    4 * (a + b / 2) / q = -(4 * e / q) := by
  rw [show a + b / 2 = -e by linarith]; ring

theorem response (e q t f g u : ℝ) :
    -(4 * e / q) + 4 * (t * f * (-t * u) + g * (-(t * (-t * u)))) =
    -4 * (e / q + t ^ 2 * ((f - g) * u)) := by ring

variable {ι : Type*} (S : Finset ι)

/-- The shift of the quadratic jet works in every finite dimension. -/
theorem shift (p x u r : ι → ℝ) (c : ℝ) :
    ∑ i ∈ S, p i * u i * (c * (x i + r i) ^ 2 - c * (r i) ^ 2) =
    ∑ i ∈ S, p i * u i * (c * (x i) ^ 2 + 2 * c * r i * x i) := by
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem moment (p h x y : ι → ℝ) (a b : ℝ) :
    ∑ i ∈ S, p i * (a + b * h i) * x i * y i =
      a * (∑ i ∈ S, p i * x i * y i) + b * ∑ i ∈ S, p i * h i * x i * y i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem axis (p x u v : ι → ℝ) (j : ι) (hx : ∀ i ∈ S, i ≠ j → x i = 0)
    (hu : u j = 0) : ∑ i ∈ S, p i * x i * u i * v i = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  by_cases he : i = j
  · simp [he, hu]
  simp [hx i hi he]

theorem kernel_pair (p x u : ι → ℝ) (h : ∑ i ∈ S, p i * (x i) ^ 2 * u i = 0) :
    ∑ i ∈ S, p i * x i * (x i * u i) = 0 := by
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem pole_sign {s c l e : ℝ} (hs : 0 < s) (hc : c < 0) (hl : l < 0) (he : 0 < e) :
    0 < (3 * c / (2 * s)) * (l / s) / e := by
  exact div_pos (mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (by linarith) (by positivity))
    (div_neg_of_neg_of_pos hl hs)) he

/-- If only one diagonal entry survives, the five-dimensional Hessian
has corank at least four after restriction. -/
theorem axis_corank {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (hd : Module.finrank ℝ X = 5) (p x : ι → ℝ) (j : ι)
    (hx : ∀ i ∈ S, i ≠ j → x i = 0) (L : ι → X →ₗ[ℝ] ℝ)
    (A : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (ha : ∀ u v, A u v = ∑ i ∈ S, p i * x i * L i u * L i v) :
    4 ≤ Module.finrank ℝ A.ker := by
  have hker : (L j).ker ≤ A.ker := by
    intro u hu
    rw [LinearMap.mem_ker]
    ext v
    rw [ha]
    exact axis S p x (fun i => L i u) (fun i => L i v) j hx (LinearMap.mem_ker.mp hu)
  have hr := (L j).range.finrank_le
  rw [Module.finrank_self] at hr
  have hh := (L j).finrank_range_add_finrank_ker
  have hm := Submodule.finrank_mono hker
  omega

end RotationMixedJet
