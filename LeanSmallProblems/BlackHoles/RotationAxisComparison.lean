module
public import LeanSmallProblems.BlackHoles.RotationAxisCurvature
public import LeanSmallProblems.BlackHoles.RotationAxisMinors
public import LeanSmallProblems.BlackHoles.RotationAxisBarrier

/-! # Nonnegativity of the full curvature expression and a removable-line estimate -/
@[expose] public section
noncomputable section
namespace RotationAxisComparison
open RotationAxisCurvature RotationAxisMinors Filter Topology

variable {ι : Type*} [Fintype ι]

def axisTerm (h k t s ω : ℝ) :=
  (-2 * h * t) * (-2 * k * s) - (-2 * h * s - ω) * (-2 * k * t + ω) +
    2 * (h * s - k * t + ω) * (2 * (h * s - k * t) + ω)

/-- Q = ⟨R(U,V)U,V⟩ in frame coordinates. The identification with
the Levi-Civita connection is made in the accompanying note. -/
def formQ (G : ι → ι → ℝ) (h k t s : ℝ) (l r x m y n : ι → ℝ) :=
  (∑ i, (horizontal h k (l i) (r i) (x i) (y i) (m i) (n i) t s +
    2 * ((y i * s - n i * t) ^ 2 + (x i * s - m i * t) ^ 2))) +
  axisTerm h k t s (∑ i, minor (x i) (m i) (y i) (n i)) +
  (∑ i, ∑ j, pair (G i j) (x i) (m i) (y i) (n i) (x j) (m j) (y j) (n j)) / 2

theorem nonnegative (G : ι → ι → ℝ) (h k t s : ℝ) (l r x m y n : ι → ℝ)
    (h3 : ∀ i, G i i ≤ 3)
    (hc : ∀ i j, 2 * |G i j| ≤ G i i + G j j)
    (h1 : ∀ i j, i ≠ j → |G i j| ≤ 1)
    (hd : ∀ i j, i ≠ j → (1 + |G i j|) ^ 2 ≤ (3 - G i i) * (3 - G j j)) :
    0 ≤ formQ G h k t s l r x m y n := by
  let ω := ∑ i, minor (x i) (m i) (y i) (n i)
  have H : -(4 * (h * s - k * t) * ω) ≤
      ∑ i, (horizontal h k (l i) (r i) (x i) (y i) (m i) (n i) t s +
        2 * ((y i * s - n i * t) ^ 2 + (x i * s - m i * t) ^ 2)) := by
    unfold ω
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [horizontal_block]
    unfold minor
    linarith [sq_nonneg
      ((h - l i) * m i - (k - r i) * x i - (y i * s - n i * t)),
      sq_nonneg ((h + l i) * n i - (k + r i) * y i + (x i * s - m i * t))]
  have E : axisTerm h k t s ω - 4 * (h * s - k * t) * ω =
      (2 * (h * s - k * t) + ω) ^ 2 + 2 * ω ^ 2 := central_block h k t s ω
  have M := (sq_nonneg _).trans (curvature_bound G x m y n h3 hc h1 hd)
  unfold formQ
  linarith only [H,E,M,sq_nonneg (2 * (h * s - k * t) + ω)]

/-- A square-root growth rate along the logarithmic tube suffices. -/
theorem cutoff {C : ℝ} (error : ℕ → ℝ)
    (bound : ∀ n : ℕ, |error n| ≤ C / (1 + (n : ℝ))) :
    Tendsto error atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => C / (1 + (n : ℝ))) atTop (𝓝 0) :=
    by
      have H := (tendsto_const_nhds (x := C)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa only [← mul_div_assoc, mul_one, mul_zero, add_comm] using H
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using ht.neg) ht
    (fun n => (abs_le.mp (bound n)).1) (fun n => (abs_le.mp (bound n)).2)

theorem distribution {main err : ℕ → ℝ} {C L : ℝ}
    (hm : Tendsto main atTop (𝓝 L))
    (h : ∀ n, 0 ≤ main n + err n)
    (bound : ∀ n : ℕ, |err n| ≤ C / (1 + (n : ℝ))) :
    0 ≤ L := by
  simpa using ge_of_tendsto (hm.add (cutoff err bound)) (Eventually.of_forall h)

/-- Transfer of a strict small-ball inequality to nearby data. -/
theorem transfer {D R ε : ℝ} {energy : ℕ → ℝ}
    (h : Tendsto energy atTop (𝓝 D)) (hd : 2 * D / R < ε) :
    ∀ᶠ n in atTop, 2 * energy n / R < ε :=
  (((h.const_mul 2).div_const R)).eventually (gt_mem_nhds hd)

end RotationAxisComparison
