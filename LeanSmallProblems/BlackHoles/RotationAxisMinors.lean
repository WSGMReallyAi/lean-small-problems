module
public import LeanSmallProblems.BlackHoles.RotationRodBalance

/-! # A finite-label estimate for the horizontal part of the curvature -/
@[expose] public section
noncomputable section
namespace RotationAxisMinors

def minor (x m y n : ℝ) := x * n - m * y

theorem pluecker (x m y n u p v q : ℝ) :
    minor x m u p * minor y n v q - minor x m v q * minor y n u p =
      minor x m y n * minor u p v q := by
  unfold minor
  ring

def block (g a b c d : ℝ) := (1 + g) * (a ^ 2 + d ^ 2) + (1 - g) * (b ^ 2 + c ^ 2)

theorem determinant {g a b c d z : ℝ} (hg : |g| ≤ 1) (hz : a * d - b * c = z) :
    2 * (1 - |g|) * |z| ≤ block g a b c d := by
  have h : 2 * |z| ≤ a ^ 2 + d ^ 2 + (b ^ 2 + c ^ 2) := by
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h]
      linarith [sq_nonneg (a - d), sq_nonneg (b + c)]
    · rw [abs_of_nonpos h]
      linarith [sq_nonneg (a + d), sq_nonneg (b - c)]
  unfold block
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hg),
    mul_le_mul_of_nonneg_right (neg_le_abs g) (show 0 ≤ a ^ 2 + d ^ 2 by positivity),
    mul_le_mul_of_nonneg_right (le_abs_self g) (show 0 ≤ b ^ 2 + c ^ 2 by positivity)]

theorem signed_pair {g a b c d z k : ℝ} (hg : |g| ≤ 1)
    (hl : 1 + |g| ≤ k) (hu : k ≤ 3 - |g|) (hz : a * d - b * c = z) :
    2 * k * z ≤ block g a b c d + 4 * z := by
  have h := determinant hg hz
  rcases le_total 0 z with H | H
  · rw [abs_of_nonneg H] at h
    linarith [mul_le_mul_of_nonneg_right hu H]
  · rw [abs_of_nonpos H] at h
    linarith [mul_le_mul_of_nonpos_right hl H]

theorem gram_bounds {a b g : ℝ} (ha : a ≤ 3) (hb : b ≤ 3)
    (h : 2 * |g| ≤ a + b) (hd : (1 + |g|) ^ 2 ≤ (3 - a) * (3 - b)) :
    1 + |g| ≤ √(3 - a) * √(3 - b) ∧ √(3 - a) * √(3 - b) ≤ 3 - |g| := by
  have hx := Real.sq_sqrt (sub_nonneg.mpr ha)
  have hy := Real.sq_sqrt (sub_nonneg.mpr hb)
  constructor
  · have hs : (1 + |g|) ^ 2 ≤ (√(3 - a) * √(3 - b)) ^ 2 := by
      rw [mul_pow,hx,hy]
      exact hd
    exact le_of_sq_le_sq hs (by positivity)
  · linarith [sq_nonneg (√(3 - a) - √(3 - b))]

variable {ι : Type*} [Fintype ι]

def pair (g x m y n : ℝ) (u p v q : ℝ) :=
  block g (minor x m u p) (minor x m v q) (minor y n u p) (minor y n v q)

/-- Ordered pairs, including diagonal labels. No bound on the label count. -/
theorem curvature_bound (G : ι → ι → ℝ) (x m y n : ι → ℝ)
    (h3 : ∀ i, G i i ≤ 3)
    (hc : ∀ i j, 2 * |G i j| ≤ G i i + G j j)
    (h1 : ∀ i j, i ≠ j → |G i j| ≤ 1)
    (hd : ∀ i j, i ≠ j → (1 + |G i j|) ^ 2 ≤ (3 - G i i) * (3 - G j j)) :
    (∑ i, √(3 - G i i) * minor (x i) (m i) (y i) (n i)) ^ 2 ≤
      (∑ i, ∑ j, pair (G i j) (x i) (m i) (y i) (n i)
        (x j) (m j) (y j) (n j)) / 2 +
      2 * (∑ i, minor (x i) (m i) (y i) (n i)) ^ 2 := by
  simp only [sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases hij : i = j
  · subst j
    have hs := Real.sq_sqrt (sub_nonneg.mpr (h3 i))
    unfold pair block minor
    linear_combination (x i * n i - m i * y i) ^ 2 * hs
  · obtain ⟨hl,hu⟩ := gram_bounds (h3 i) (h3 j) (hc i j) (hd i j hij)
    have H := signed_pair (h1 i j hij) hl hu
      (pluecker (x i) (m i) (y i) (n i) (x j) (m j) (y j) (n j))
    unfold pair
    linarith

theorem unit_ball {a b g : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) (hg : |g| ≤ 1) :
    (1 + |g|) ^ 2 ≤ (3 - a) * (3 - b) := by
  calc
    _ ≤ (1 + 1 : ℝ) ^ 2 := by gcongr
    _ = (3 - (1 : ℝ)) * (3 - 1) := by norm_num
    _ ≤ _ := by gcongr; linarith

/-- Converse for the two-label remainder, testing opposite diagonal minors. -/
theorem necessary {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 < C)
    (test : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ A * u ^ 2 + B * v ^ 2 - 2 * C * u * v) :
    C ^ 2 ≤ A * B := by
  rcases ha.eq_or_lt with h | h
  · subst A
    have t' := test ((B + 1) / C) 1 (by positivity) zero_le_one
    field_simp at t'
    linarith [mul_nonneg hb (sq_nonneg C)]
  · apply le_of_mul_le_mul_left _ h
    linarith [test C A hc.le ha]

end RotationAxisMinors
