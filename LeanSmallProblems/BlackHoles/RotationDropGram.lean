module
public import LeanSmallProblems.BlackHoles.RotationFacePool

/-! # Orthogonal pair of electric and magnetic linear forms -/
@[expose] public section
noncomputable section
namespace RotationDropGram

variable {ι : Type*} [Fintype ι]

def size (x y : ι → ℝ) := ∑ i, (x i ^ 2 + y i ^ 2)
def radial (x y p q : ι → ℝ) := ∑ i, (x i * p i + y i * q i)
def skew (x y p q : ι → ℝ) := ∑ i, (y i * p i - x i * q i)

theorem nonneg (x y : ι → ℝ) : 0 ≤ size x y :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem two_forms (x y p q : ι → ℝ) :
    radial x y p q ^ 2 + skew x y p q ^ 2 ≤ size x y * size p q := by
  let r := radial x y p q
  let c := skew x y p q
  let d := size x y
  have H : 0 ≤ ∑ i, (d ^ 2 * (p i ^ 2 + q i ^ 2) +
      (r ^ 2 + c ^ 2) * (x i ^ 2 + y i ^ 2) -
      2 * d * r * (x i * p i + y i * q i) - 2 * d * c * (y i * p i - x i * q i)) := by
    apply Finset.sum_nonneg
    intro i _
    linarith only [sq_nonneg (d * p i - r * x i - c * y i),
      sq_nonneg (d * q i - r * y i + c * x i)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at H
  have H' : 0 ≤ d ^ 2 * size p q + (r ^ 2 + c ^ 2) * d - 2 * d * r * r - 2 * d * c * c := by
    unfold size
    change 0 ≤ d ^ 2 * (∑ i, (p i ^ 2 + q i ^ 2)) +
      (r ^ 2 + c ^ 2) * (∑ i, (x i ^ 2 + y i ^ 2)) -
      2 * d * r * (∑ i, (x i * p i + y i * q i)) -
      2 * d * c * (∑ i, (y i * p i - x i * q i))
    simp only [Finset.mul_sum]
    exact H
  rcases (nonneg x y).eq_or_lt with h|h
  · have hz (i : ι) : x i ^ 2 + y i ^ 2 = 0 :=
      le_antisymm ((Finset.single_le_sum (f := fun j => x j ^ 2 + y j ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ i)).trans h.ge) (by positivity)
    have hx (i : ι) : x i = 0 := by nlinarith [hz i, sq_nonneg (y i)]
    have hy (i : ι) : y i = 0 := by nlinarith [hz i, sq_nonneg (x i)]
    simp [radial, skew, size, hx, hy]
  · apply le_of_mul_le_mul_left _ h
    change d * (r ^ 2 + c ^ 2) ≤ d * (d * size p q)
    linarith only [H']

theorem scalar_form (x y v : ι → ℝ) {b s : ℝ}
    (h : ∀ i, |v i| ≤ b * s) :
    |∑ i, (x i ^ 2 - y i ^ 2) * v i| ≤ size x y * b * s := by
  unfold size
  rw [mul_assoc, Finset.sum_mul]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul (abs_sub_le_iff.mpr ⟨by nlinarith [sq_nonneg (y i)],
    by nlinarith [sq_nonneg (x i)]⟩) (h i) (abs_nonneg _) (by positivity)

end RotationDropGram
