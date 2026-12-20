module
public import LeanSmallProblems.BlackHoles.RotationFaceProbe

/-! # A single logarithm for an entire block, with independent potentials -/
@[expose] public section
noncomputable section
namespace RotationFacePool
variable {ι : Type*} [Fintype ι]

def dot (a x p : ι → ℝ) := ∑ i, a i*x i*p i

theorem cs (a x p : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    dot a x p ^ 2 ≤ dot a x x * dot a p p := by
  let r := fun i => Real.sqrt (a i)
  have e (u v : ι → ℝ) : (∑ i, (r i*u i)*(r i*v i)) = dot a u v := by
    apply Finset.sum_congr rfl
    intro i _
    rw [show r i * u i * (r i * v i) = Real.sqrt (a i) ^ 2 * u i * v i by unfold r; ring,
      Real.sq_sqrt (ha i)]
  have H := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => r i*x i) (fun i => r i*p i)
  simp only [sq, e] at H
  exact (sq (dot a x p)).le.trans H

theorem gap (a x m : ι → ℝ) (P : ℝ) :
    (1 + dot a x x) * (dot a m m + P^2) - (P + dot a x m)^2 =
    (∑ i, a i * (m i - x i * P)^2) + (dot a x x * dot a m m - dot a x m^2) := by
  have h : (∑ i, a i * (m i - x i * P)^2) =
      dot a m m - 2*P*dot a x m + P^2*dot a x x := by
    simp only [dot, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [h]
  ring

theorem lower (a x m p : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    let W := 1 + dot a x x
    let P := dot a x p
    W * dot a p p + (∑ i, a i*(m i - x i*P)^2) / W ≤
    dot a p p + dot a m m + 2 * dot a x x * dot a p p - (P + dot a x m)^2 / W := by
  intro W P
  have hx : 0 ≤ dot a x x := by
    apply Finset.sum_nonneg
    intro i _
    rw [mul_assoc]
    exact mul_nonneg (ha i) (mul_self_nonneg _)
  have hw : 0 < W := by unfold W; linarith
  have H : P^2 ≤ dot a x x * dot a p p := cs a x p ha
  have E : (∑ i, a i*(m i - x i*P)^2) + (P + dot a x m)^2 ≤
      W * (dot a m m + P^2) := by
    unfold W
    linarith only [gap a x m P, cs a x m ha]
  field_simp
  unfold W at *
  linarith only [E, mul_le_mul_of_nonneg_left H hw.le]

theorem pair (a x q : ι → ℝ) (G : ι → ι → ℝ) (z : ℝ) :
    (1 + dot a x x) * dot a q q +
      (∑ i, a i*x i*x i * (2*(∑ j, (1-G i j)*q j^2) + 4*z^2)) + 4*z*dot a x q =
    (∑ i, a i * (q i + 2*x i*z)^2) +
      ∑ i, a i*x i*x i * ∑ j, (a j + 2 - 2 * G i j)*q j^2 := by
  have H (i : ι) : (∑ j, (a j + 2 - 2 * G i j)*q j^2) =
      dot a q q + 2*(∑ j, (1-G i j)*q j^2) := by
    simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  simp_rw [H]
  rw [add_mul,one_mul]
  unfold dot
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

theorem choose {m M : ℝ} (h : 2 * M - 2 < 1 + m) (hm : -1 < m) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 + m ∧ 0 < a + 2 - 2*M :=
  ⟨1 + m, by linarith, le_rfl, by linarith⟩

def energy (G : ι → ι → ℝ) (a x m p q : ι → ℝ) (z : ℝ) :=
  let W := 1 + dot a x x
  (dot a p p + dot a m m + 2*(∑ i, a i*x i*x i * ∑ j, (1+G i j)*p j^2) +
    (∑ i, a i*x i*x i * (2*(∑ j, (1-G i j)*q j^2) + 4*z^2)) + 4*z*dot a x q -
    (dot a x p + dot a x m)^2 / W) / W

def rest (a x m p q : ι → ℝ) (z δ : ℝ) :=
  let W := 1 + dot a x x
  ((∑ i, a i*(m i - x i*dot a x p)^2) / W + (∑ i, a i*(q i + 2*x i*z)^2) +
    dot a x x * (δ * ∑ j, q j^2)) / W

theorem estimate (G : ι → ι → ℝ) (a x m p q : ι → ℝ) (z δ : ℝ)
    (ha : ∀ i, 0 ≤ a i) (h : ∀ i j, a j ≤ 1 + G i j)
    (k : ∀ i j, δ ≤ a j + 2 - 2 * G i j) :
    dot a p p - dot a q q + rest a x m p q z δ ≤ energy G a x m p q z := by
  have hu (i : ι) : 0 ≤ a i*x i*x i := by
    rw [mul_assoc]
    exact mul_nonneg (ha i) (mul_self_nonneg _)
  have hw : 0 < 1 + dot a x x := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun i _ => hu i)
  have H : dot a x x * dot a p p ≤ ∑ i, a i*x i*x i * ∑ j, (1+G i j)*p j^2 := by
    unfold dot
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hu i)
    apply Finset.sum_le_sum
    intro j _
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (h i j) (sq_nonneg _)
  have K : dot a x x * (δ * ∑ j, q j^2) ≤
      ∑ i, a i*x i*x i * ∑ j, (a j + 2 - 2 * G i j)*q j^2 := by
    unfold dot
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hu i)
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (k i j) (sq_nonneg _)
  unfold rest energy
  dsimp only
  rw [← le_sub_iff_add_le, div_sub_div_same, le_div_iff₀ hw]
  linarith only [lower a x m p ha,pair a x q G z,H,K]

theorem paired (G : ι → ι → ℝ) (a x y m n p q : ι → ℝ) (z δ : ℝ)
    (ha : ∀ i, 0 ≤ a i) (h : ∀ i j, a j ≤ 1 + G i j)
    (k : ∀ i j, δ ≤ a j + 2 - 2 * G i j) :
    rest a x m p q z δ + rest a y n q p (-z) δ ≤
    energy G a x m p q z + energy G a y n q p (-z) := by
  linarith only [estimate G a x m p q z δ ha h k,estimate G a y n q p (-z) δ ha h k]

end RotationFacePool
