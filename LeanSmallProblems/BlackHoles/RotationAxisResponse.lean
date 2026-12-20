module
public import LeanSmallProblems.BlackHoles.RotationAxisSpread

/-! # Angular response and the limit in which the center recedes -/
@[expose] public section
noncomputable section
namespace RotationAxisResponse
open scoped RealInnerProductSpace
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- w represents the response in the energy Hilbert space. -/
theorem eliminate (d : ℝ) (w : E) (f : E → ℝ)
    (hw : ∀ v, f v = ⟪v, w⟫) :
    (∀ v, 0 ≤ d + ‖v‖ ^ 2 - 4 * f v) ↔ 4 * ‖w‖ ^ 2 ≤ d := by
  have he (v : E) : d + ‖v‖ ^ 2 - 4 * f v =
      d - 4 * ‖w‖ ^ 2 + ‖v - (2 : ℝ) • w‖ ^ 2 := by
    rw [hw, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  constructor
  · intro h
    specialize h ((2 : ℝ) • w)
    rw [he, sub_self, norm_zero] at h
    linarith
  intro h v
  rw [he]
  linarith [sq_nonneg ‖v - (2 : ℝ) • w‖]

theorem shift {ι : Type*} (q : ι → ℝ) (p : ℕ → ι → ℝ)
    (hp : ∀ n i, 0 ≤ p n i) (ht : ∀ i, Tendsto (fun n => p n i) atTop (𝓝 0)) :
    (∀ n i, 0 ≤ q i + p n i) ↔ ∀ i, 0 ≤ q i := by
  constructor
  · intro h i
    have t := (ht i).const_add (q i)
    rw [add_zero] at t
    exact ge_of_tendsto t (Eventually.of_forall (fun n => h n i))
  intro h n i
  exact add_nonneg (h i) (hp n i)

theorem bound {q d : ℝ} (hd : 0 < d) :
    4 * q / d ≤ 1 ↔ 4 * q ≤ d := by
  rw [div_le_iff₀ hd, one_mul]

theorem strict {q d p : ℝ} (hd : 0 < d) (hp : 0 < p)
    (h : 4 * q + p ≤ d) : 4 * q / d < 1 := by
  rw [div_lt_iff₀ hd]
  linarith

theorem contrast (s : ℝ) :
    0 ≤ 1 + (3 - s ^ 2) ↔ s ^ 2 ≤ 4 := by
  constructor <;> intro h <;> linarith

theorem change (s r : ℝ) :
    -2 * ((4 + s ^ 2) * r + (4 - s ^ 2) * (1 - r) -
      ((4 - s ^ 2) * r + (4 + s ^ 2) * (1 - r))) =
      -4 * s ^ 2 * (2 * r - 1) := by ring

end RotationAxisResponse
