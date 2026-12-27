module
public import LeanSmallProblems.BlackHoles.RotationFacePool

/-! # Finite Gram tests for joint electric, magnetic and twist potentials -/
@[expose] public section
noncomputable section
namespace RotationVectorGram

variable {ι : Type*} [Fintype ι]

theorem symmSum (A B : ι → ι → ℝ)
    (h : ∀ i j, A i j + A j i ≤ B i j + B j i) :
    ∑ i, ∑ j, A i j ≤ ∑ i, ∑ j, B i j := by
  have H : ∑ i, ∑ j, (A i j + A j i) ≤ ∑ i, ∑ j, (B i j + B j i) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
  simp only [Finset.sum_add_distrib] at H
  rw [Finset.sum_comm (f := fun i j => A j i), Finset.sum_comm (f := fun i j => B j i)] at H
  linarith

theorem expand (k t : ℝ) (G : ι → ι → ℝ) (x p : ι → ℝ) :
    ∑ i, ∑ j, (k + t * G i j) * x i * p j =
    k * (∑ i, x i) * (∑ j, p j) + t * (∑ i, ∑ j, G i j * x i * p j) := by
  rw [mul_assoc k, Finset.sum_mul]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem longitudinal (a : ℝ) (G : ι → ι → ℝ) (x p : ι → ℝ)
    (ha : 0 < a) (hs : ∀ i j, G i j = G j i)
    (hlo : ∀ i j, i ≠ j → a ≤ 2 + 2 * G i j)
    (hh : ∀ v : ι → ℝ, (∀ i, 0 ≤ v i) →
      (a - 1) * (∑ i, v i) ^ 2 ≤ ∑ i, ∑ j, G i j * v i * v j) :
    0 ≤ (2 - a) * (∑ i, x i ^ 2) * (∑ j, p j ^ 2) +
      2 * (∑ i, ∑ j, G i j * x i ^ 2 * p j ^ 2) - a * (∑ i, x i * p i) ^ 2 := by
  let v := fun i => |x i * p i|
  have hv : ∀ i, 0 ≤ v i := fun _ => abs_nonneg _
  have hS : (∑ i, x i * p i) ^ 2 ≤ (∑ i, v i) ^ 2 := by
    rw [← sq_abs (∑ i, x i * p i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 2
  have H : (2 - a) * (∑ i, v i) * (∑ j, v j) + 2 * (∑ i, ∑ j, G i j * v i * v j) ≤
      (2 - a) * (∑ i, x i ^ 2) * (∑ j, p j ^ 2) +
        2 * (∑ i, ∑ j, G i j * x i ^ 2 * p j ^ 2) := by
    rw [← expand, ← expand]
    apply symmSum
    intro i j
    by_cases h : i = j
    · subst j
      dsimp [v]
      rw [mul_assoc, ← sq, sq_abs, mul_pow]
      exact le_of_eq (by ring)
    rw [hs j i]
    have e : 0 ≤ 2 - a + 2 * G i j := by linarith [hlo i j h]
    dsimp [v]
    simp only [abs_mul]
    have b := mul_nonneg e (sq_nonneg (|x i| * |p j| - |x j| * |p i|))
    rw [sub_sq, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs, sq_abs] at b
    linarith only [b]
  linarith only [H, hh v hv, mul_le_mul_of_nonneg_left hS ha.le]

/-- Signed products of the potentials and magnetic derivatives are essential. -/
theorem transverse (a : ℝ) (G : ι → ι → ℝ) (c x q : ι → ℝ)
    (hs : ∀ i j, G i j = G j i)
    (hg : ∀ i j, 2 * G i j ≤ G i i + G j j)
    (hd : ∀ i, (c i) ^ 2 = 3 + a - G i i)
    (hp : ∀ i j, i ≠ j → 1 + G i j ≤ c i * c j) :
    2 * (∑ i, c i * x i * q i) ^ 2 ≤
    (2 + a) * (∑ i, x i ^ 2) * (∑ j, q j ^ 2) -
      2 * (∑ i, ∑ j, G i j * x i ^ 2 * q j ^ 2) + (4 + a) * (∑ i, x i * q i) ^ 2 := by
  have E : 2 * (∑ i, c i * x i * q i) ^ 2 - (4 + a) * (∑ i, x i * q i) ^ 2 =
      ∑ i, ∑ j, (2 * c i * c j - (4 + a)) * (x i * q i) * (x j * q j) := by
    rw [sq, sq, Finset.sum_mul, Finset.sum_mul (f := fun i => x i * q i)]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [← sub_le_iff_le_add, E, sub_eq_add_neg, ← neg_mul, ← expand]
  apply symmSum
  intro i j
  by_cases h : i = j
  · subst j
    have e : 2 * c i * c i - (4 + a) = 2 + a + -2 * G i i := by linarith [hd i]
    rw [e]
    exact le_of_eq (by ring)
  rw [hs j i]
  have L : 0 ≤ 2 + a + -2 * G i j + (2 * c i * c j - (4 + a)) := by
    linarith [hp i j h]
  have R : 0 ≤ 2 + a + -2 * G i j - (2 * c i * c j - (4 + a)) := by
    linarith [hd i, hd j, hg i j, sq_nonneg (c i - c j)]
  linarith only [mul_nonneg L (sq_nonneg (x i * q j - x j * q i)),
    mul_nonneg R (sq_nonneg (x i * q j + x j * q i))]

end RotationVectorGram
