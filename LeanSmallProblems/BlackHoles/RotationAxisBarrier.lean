module
public import LeanSmallProblems.BlackHoles.RotationRodBalance

/-! # Logarithmic barriers for the electrostatic problem -/
@[expose] public section
noncomputable section
namespace RotationAxisBarrier
open Real

def weight (g s : ℝ) := 2 * g * s ^ 2 / (1 + g * s ^ 2)

theorem weight_bounds {g : ℝ} (hg : 0 < g) (s : ℝ) :
    0 ≤ weight g s ∧ weight g s ≤ 2 := by
  unfold weight
  constructor
  · positivity
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem log_first {g : ℝ} (hg : 0 < g) (s : ℝ) :
    HasDerivAt (fun t : ℝ => log (1 + g * t ^ 2)) (2 * g * s / (1 + g * s ^ 2)) s := by
  have h : 0 < 1 + g * s ^ 2 := by positivity
  convert ((((hasDerivAt_id' s).pow 2).const_mul g).const_add 1).log h.ne' using 1
  simp only [Pi.pow_apply]
  ring

theorem log_second {g : ℝ} (hg : 0 < g) (s : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * g * t / (1 + g * t ^ 2))
      (2 * g * (1 - g * s ^ 2) / (1 + g * s ^ 2) ^ 2) s := by
  have h : 0 < 1 + g * s ^ 2 := by positivity
  convert ((hasDerivAt_id' s).const_mul (2 * g)).div
    ((((hasDerivAt_id' s).pow 2).const_mul g).const_add 1) h.ne' using 1
  simp only [Pi.pow_apply]
  ring

/-- The chain rule for log(1+g s²) leaves one independent nonnegative square.
Here k is the contribution of all other labels to -Δu. -/
theorem log_square {g : ℝ} (hg : 0 < g) (s p a k : ℝ) :
    2 * g * (1 - g * s ^ 2) / (1 + g * s ^ 2) ^ 2 * (p - s * a) ^ 2 +
    weight g s * (a ^ 2 + g * p ^ 2 + k) =
    g * p ^ 2 + weight g s * k +
    g * ((1 - g * s ^ 2) * p - 2 * s * a) ^ 2 / (1 + g * s ^ 2) ^ 2 := by
  unfold weight
  have h : 0 < 1 + g * s ^ 2 := by positivity
  field_simp
  ring

theorem penalty {g u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 2) :
    -(2 * max 0 (-g)) ≤ u * g := by
  rcases le_total 0 g with h | h
  · linarith [mul_nonneg hu h, le_max_left (0 : ℝ) (-g)]
  · linarith [mul_le_mul_of_nonpos_right hu' h, le_max_right (0 : ℝ) (-g)]

variable {ι : Type*} [Fintype ι]

/-- G has vanishing diagonal here, with the positive diagonal stored in g. -/
theorem barrier (g u c e : ι → ℝ) (G : ι → ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (he : ∀ i, 0 ≤ e i)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 2)
    (cert : ∀ j, 1 + ∑ i, c i * (2 * max 0 (-G i j)) ≤ c j * g j) :
    (∑ j, e j) ≤ ∑ i, c i * (g i * e i + u i * ∑ j, G i j * e j) := by
  have H (j : ι) : 1 ≤ c j * g j + ∑ i, c i * (u i * G i j) := by
    have h : (∑ i, -(c i * (2 * max 0 (-G i j)))) ≤ ∑ i, c i * (u i * G i j) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (penalty (hu i).1 (hu i).2) (hc i)
    rw [Finset.sum_neg_distrib] at h
    linarith [cert j]
  calc
    _ ≤ ∑ j, (c j * g j + ∑ i, c i * (u i * G i j)) * e j := by
      apply Finset.sum_le_sum
      intro j _
      exact le_mul_of_one_le_left (he j) (H j)
    _ = _ := by
      simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm (f := fun j i => c i * (u i * (G i j * e j)))]

theorem two_opposite {r : ℝ} (hr : 0 ≤ r) (h : r < 3) :
    ∃ c : ℝ, 0 < c ∧ 1 + c * (2 * max 0 (-(1 - r))) ≤ c * (1 + r) := by
  let a := 1 + r - 2 * max 0 (-(1 - r))
  have ha : 0 < a := by
    unfold a
    rcases le_total 0 (-(1 - r)) with H | H
    · rw [max_eq_right H]; linarith
    · rw [max_eq_left H]; linarith
  refine ⟨1 / a, by positivity, ?_⟩
  field_simp
  unfold a
  linarith

end RotationAxisBarrier
