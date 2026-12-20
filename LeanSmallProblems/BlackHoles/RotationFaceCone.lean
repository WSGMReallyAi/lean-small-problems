module
public import LeanSmallProblems.BlackHoles.RotationFaceSlope

/-! # Quadratic tests and supporting lines for signed blocks -/
@[expose] public section
noncomputable section
namespace RotationFaceCone
open Set RotationFaceSlope

theorem support (f u v : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (u t) t)
    (hu : ∀ t, HasDerivAt u (v t) t) (hv : ∀ t, 0 ≤ v t) :
    f 0 + u 0 ≤ f 1 := by
  have he : (0 : ℝ) ≤ 1 := zero_le_one
  have H := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
    (fun t _ => (hu t).continuousAt.continuousWithinAt)
    (fun t _ => (hu t).hasDerivWithinAt) (fun t _ => hv t)
  have D (t : ℝ) := (hf t).sub ((hasDerivAt_id' t).mul_const (u 0))
  have h : MonotoneOn (fun t => f t - t * u 0) (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t _ => (D t).continuousAt.continuousWithinAt)
      (fun t _ => (D t).hasDerivWithinAt)
    intro t ht
    have h₀ : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    simpa only [one_mul, sub_nonneg] using H (left_mem_Icc.mpr he) h₀ h₀.1
  have e := h (left_mem_Icc.mpr he) (right_mem_Icc.mpr he) he
  dsimp at e
  linarith

variable {ι : Type*} [Fintype ι]

theorem shear (K l : ι → ℝ) (k h a d : ℝ)
    (H : k * (a * d ^ 2) ≤ h + (∑ i, l i * K i) * (a * d ^ 2)) :
    0 ≤ h + (∑ i, l i * (K i * a * d^2)) - k * a * d^2 := by
  rw [Finset.sum_mul] at H
  simp only [mul_assoc] at H ⊢
  linarith

theorem dual {g : ι → ℝ} {K : ι → ι → ℝ} {w c : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hp : 0 < ∑ i, w i)
    (hc : ∀ i, 0 ≤ c i) (h : ∀ j, 1 ≤ g j * c j + 2 * (∑ i, c i * K i j))
    (hd : ∀ i, g i * w i + 2 * (∑ j, w j * K i j) ≤ 0) : False := by
  have H := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    mul_le_mul_of_nonneg_left (h j) (hw j)
  have D := Finset.sum_nonpos (s := Finset.univ) fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (hc i) (hd i)
  have swap : (∑ j, w j * (2 * ∑ i, c i * K i j)) =
      ∑ i, c i * (2 * ∑ j, w j * K i j) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intros
    ring
  simp only [mul_add, mul_one, Finset.sum_add_distrib] at H D
  rw [swap, show (∑ j, w j * (g j * c j)) = ∑ i, c i * (g i * w i) by
    apply Finset.sum_congr rfl; intros; ring] at H
  linarith

theorem no_rays {g : ι → ℝ} {K : ι → ι → ℝ} {M : ℝ} {w : ι → ℝ}
    (hg : ∀ i, 0 < g i) (hw : ∀ i, 0 ≤ w i) (hp : 0 < ∑ i, w i)
    (hd : ∀ i, g i * w i + 2 * (∑ j, w j * K i j) ≤ 0) : ¬Near g K 1 M := by
  intro hn
  obtain ⟨_,hc,h⟩ := certificate hg hn
  exact dual hw hp hc h hd

theorem signed (G : ι → ι → ℝ) (g v s : ι → ℝ) :
    (∑ i, v i * (2 * ∑ j, (1 + s i * s j * G i j) * v j - g i * v i)) =
    2 * ((∑ i, v i)^2 + ∑ i, ∑ j, (s i * v i) * (s j * v j) * G i j) -
      ∑ i, g i * v i^2 := by
  rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_sub, mul_add, ← mul_assoc, mul_comm (v i) 2, mul_assoc,
    show v i * (g i * v i) = g i * v i^2 by ring, ← mul_add,
    Finset.mul_sum (a := v i), Finset.mul_sum (a := v i), ← Finset.sum_add_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intros
  ring

theorem equal_rows {n g d : ℝ} (x : ι → ℝ)
    (h : (∑ i, x i) ^ 2 ≤ n * ∑ i, (x i) ^ 2) (hd : 0 ≤ d) :
    (g - 2*d*(n-1)) * (∑ i, (x i)^2) ≤
    (g + 2*d) * (∑ i, (x i)^2) - 2*d*(∑ i, x i)^2 := by
  linarith only [mul_le_mul_of_nonneg_left h hd]

end RotationFaceCone
