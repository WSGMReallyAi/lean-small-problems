module
public import LeanSmallProblems.BlackHoles.RotationEnvelopeWork

/-! # Simultaneous charge comparisons for rotating minimizers -/
@[expose] public section
noncomputable section
namespace RotationPoolWork
variable {ι : Type*} [Fintype ι]

/-- The pointwise square used after integrating the static first variation by parts. -/
theorem square {s t v f : ℝ} (hs : 0 < s) :
    -(t ^ 2 * f ^ 2 / (2 * s)) ≤ s * v ^ 2 / 2 - t * f * v := by
  field_simp
  linarith only [sq_nonneg (s * v - t * f)]

/-- The comparison keeps all magnetic energies until the final inequality. -/
theorem deleteMagnetic {E H d z : ι → ℝ} {m W : ℝ} (h : ∀ i, 0 ≤ H i)
    (hd : ∀ i, d i = E i - H i) (hz : ∀ i, z i ≤ 1)
    (hc : W ≤ m - ∑ i, H i + ∑ i, z i * E i) :
    W ≤ m + ∑ i, z i * d i := by
  have e : (∑ i, z i * E i) ≤ (∑ i, H i) + ∑ i, z i * d i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [hd]
    linarith only [mul_le_mul_of_nonneg_right (hz i) (h i)]
  linarith

/-- Each choice of signed charge changes gives a bound with one rotation cost. -/
theorem directional {W m base R t L P D : ℝ} (ht : 0 < t)
    (hr : m ≤ base + R) (hs : base + t * P - t ^ 2 * L / 4 ≤ W)
    (hc : W ≤ m + t * D) :
    P - D ≤ t * L / 4 + R / t := by
  field_simp
  linarith

theorem joint {p d : ι → ℝ} {B : ℝ}
    (h : ∀ z : ι → ℝ, (∀ i, |z i| ≤ 1) →
      (∑ i, z i * p i) - (∑ i, z i * d i) ≤ B) :
    (∑ i, |p i - d i|) ≤ B := by
  let z := fun i => if d i ≤ p i then (1 : ℝ) else -1
  have he : ∀ i, |z i| ≤ 1 := by
    intro i
    unfold z
    split <;> norm_num
  refine le_trans (le_of_eq ?_) (h z he)
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold z
  split
  · rw [abs_of_nonneg (by linarith)]
    ring
  · rw [abs_of_nonpos (by linarith)]
    ring

/-- A lower bound on the gain from doubling squared charges suffices to normalize. -/
theorem positive {W m base R L D : ℝ} (hr : m ≤ base + R)
    (hs : base + L ≤ W) (hc : W ≤ m + D) (hl : R < L) :
    0 < D := by linarith

/-- Rational lower estimate for the static integral of exp(-k(1-s)). -/
theorem staticLower {k : ℝ} (hk : 0 < k) :
    1 / (1 + k) ≤ (1 - Real.exp (-k)) / k := by
  rw [Real.exp_neg, div_le_div_iff₀ (by positivity) hk]
  have hp := Real.exp_pos k
  field_simp
  linarith only [Real.add_one_le_exp k]

/-- Five independent fields, h=200 and |J|≤1. Inputs are the joint lower and
single-coordinate upper estimates proved in the analysis note. -/
theorem fifth {J D d : ℝ} (hj : |J| ≤ 1) :
    let a : ℝ := 25 / 20000
    let k : ℝ := (55 + 4 * 25) / 20000
    let L : ℝ := (55 ^ 2 + 4 * (1 + 16 + 81 + 256 + 625)) / 20000 ^ 2
    let R : ℝ := 4 * J ^ 2 / 200 ^ 4
    55 / 20000 - L / 2 - (L / 80 + 20 * R) ≤ D →
    d ≤ a * (1 - k / 2 + (L + 4 * a * k) / 3 + k ^ 2 / 6) +
      5 * a ^ 2 / 80 + 20 * R →
    0 < D ∧ d / D ≤ 797017469 / 1754276380 ∧
      (797017469 : ℝ) / 1754276380 < 5 / 11 := by
  intro a k L R hl hu
  have h : J ^ 2 ≤ 1 := by
    rw [abs_le] at hj
    nlinarith
  dsimp [a, k, L, R] at hl hu
  have hd : 0 < D := by linarith only [h, hl]
  refine ⟨hd, (div_le_iff₀ hd).mpr ?_, by norm_num⟩
  linarith only [h, hl, hu]

end RotationPoolWork
