module
public import LeanSmallProblems.BlackHoles.RotationDropGram

/-! # Estimates for errors involving the scalar derivatives -/
@[expose] public section
noncomputable section
namespace RotationLensError
open RotationDropGram

theorem mixed {ι : Type*} [Fintype ι] (x y p q s : ι → ℝ) {a : ℝ}
    (hs : ∀ i, |s i| ≤ a) :
    (∑ i, (x i * q i + y i * p i) * s i) ^ 2 ≤ a ^ 2 * size x y * size p q := by
  let u := fun i => x i * s i
  let v := fun i => y i * s i
  have hu : size u v ≤ a ^ 2 * size x y := by
    unfold size
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    dsimp [u, v]
    have h := pow_le_pow_left₀ (abs_nonneg _) (hs i) 2
    rw [sq_abs] at h
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (x i)),
      mul_le_mul_of_nonneg_right h (sq_nonneg (y i))]
  have h₁ : (∑ i, (x i * q i + y i * p i) * s i) = radial u v q p := by
    unfold radial
    apply Finset.sum_congr rfl
    intro i _
    dsimp [u, v]
    ring
  rw [h₁]
  have h := two_forms u v q p
  rw [show size q p = size p q by simp [size, add_comm]] at h
  linarith only [h, sq_nonneg (skew u v q p),
    mul_le_mul_of_nonneg_right hu (nonneg p q)]

theorem coefficients (t w : ℝ) :
    |t ^ 2 - w ^ 2| ≤ w ^ 2 + t ^ 2 ∧ |2 * w * t| ≤ w ^ 2 + t ^ 2 := by
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [sq_nonneg w, sq_nonneg t, sq_nonneg (w + t), sq_nonneg (w - t)]

theorem fractions (s t : ℝ) :
    let h := (1 + s ^ 2) ^ 2 + t ^ 2
    s ^ 2 ≤ h ∧ s ^ 3 ≤ h ∧ |t| * s ≤ h := by
  dsimp
  have ha := sq_nonneg (|t|-s)
  rw [sub_sq, sq_abs] at ha
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [ha, sq_nonneg s, sq_nonneg (s ^ 2),
    sq_nonneg t, mul_nonneg (sq_nonneg s) (sq_nonneg (s - 1))]

theorem absorb {k a b g err : ℝ}
    (h : k ^ 2 + 2 * b ^ 2 ≤ g)
    (he : -(8 * a * b + 32 * a * k) ≤ err) :
    k ^ 2/2 - 520 * a ^ 2 ≤ g + err := by
  linarith only [h, he, sq_nonneg (k - 32 * a), sq_nonneg (b - 2 * a)]

end RotationLensError
