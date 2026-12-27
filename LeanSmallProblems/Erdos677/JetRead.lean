module

public import LeanSmallProblems.Erdos677.JetMass

/-!
# 逐格允许集合与任意线性读数的平方和下界

只需给每格到试探权重的距离下界，允许集合不必是区间。
格、观测均可取任意类型，求和限于有限子集。
-/

@[expose] public section
namespace Erdos677.JetRead
open Finset JetMass

variable {ι α : Type*} (S : Finset ι) (A : Finset α)
  (x : ι → ℝ) (w : α → ι → ℝ) (c : α → ℝ) (b : α → ℝ)

def joint (i : ι) : ℝ := ∑ j ∈ A, c j * w j i

theorem reading (hb : ∀ j ∈ A, ∑ i ∈ S, w j i * x i = b j) :
    ∑ i ∈ S, joint A w c i * x i = ∑ j ∈ A, c j * b j := by
  simp only [joint, sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [← mul_sum, hb j hj]

/-- 各格到试探值的平方距离可相加。观测允许相交或线性相关。 -/
theorem certificate (hb : ∀ j ∈ A, ∑ i ∈ S, w j i * x i = b j)
    (cost : ι → ℝ) (hc : ∀ i ∈ S, cost i ≤ (x i - joint A w c i) ^ 2) :
    2 * (∑ j ∈ A, c j * b j) + (∑ i ∈ S, cost i) - energy S (joint A w c)
      ≤ energy S x := by
  rw [← reading S A x w c b hb, mul_sum]
  unfold energy
  rw [← sum_add_distrib, ← sum_sub_distrib]
  exact sum_le_sum fun i hi ↦ by nlinarith [hc i hi]

/-- 对闭区间，最近点由截断给出。 -/
def clip (l u t : ℝ) := min u (max l t)

theorem closest {l u y : ℝ} (t : ℝ) (h₁ : l ≤ y) (h₂ : y ≤ u) :
    (clip l u t - t)^2 ≤ (y - t)^2 := by
  unfold clip
  rcases le_total t l with ht|ht
  · rw [max_eq_left ht, min_eq_right (h₁.trans h₂)]
    exact pow_le_pow_left₀ (sub_nonneg.mpr ht) (by linarith) _
  rw [max_eq_right ht]
  rcases le_total t u with hu|hu
  · rw [min_eq_right hu, sub_self]
    nlinarith
  rw [min_eq_left hu, ← neg_sq, ← neg_sq (y - t)]
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

theorem intervals (hb : ∀ j ∈ A, ∑ i ∈ S, w j i * x i = b j)
    (l u : ι → ℝ) (hl : ∀ i ∈ S, l i ≤ x i) (hu : ∀ i ∈ S, x i ≤ u i) :
    2 * (∑ j ∈ A, c j * b j) +
      energy S (fun i ↦ clip (l i) (u i) (joint A w c i) - joint A w c i) -
      energy S (joint A w c) ≤ energy S x :=
  certificate S A x w c b hb _ fun i hi ↦ closest _ (hl i hi) (hu i hi)

/-- 同时通过截断和线性约束的向量就是唯一的最小平方和解。 -/
theorem optimal (y l u : ι → ℝ)
    (hx : ∀ j ∈ A, ∑ i ∈ S, w j i * x i = b j)
    (hy : ∀ j ∈ A, ∑ i ∈ S, w j i * y i = b j)
    (hl : ∀ i ∈ S, l i ≤ x i) (hu : ∀ i ∈ S, x i ≤ u i)
    (he : ∀ i ∈ S, y i = clip (l i) (u i) (joint A w c i)) :
    energy S y + energy S (fun i ↦ x i - y i) ≤ energy S x := by
  have hz : ∑ i ∈ S, joint A w c i * (x i - y i) = 0 := by
    simp only [mul_sub, sum_sub_distrib, reading S A x w c b hx, reading S A y w c b hy,
      sub_self]
  unfold energy
  rw [← sum_add_distrib, ← add_zero (∑ i ∈ S, x i ^ 2), ← mul_zero (-(2 : ℝ)), ← hz,
    mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hp : 0 ≤ (y i - joint A w c i) * (x i - y i) := by
    rw [he i hi]
    unfold clip
    rcases le_total (joint A w c i) (l i) with ht|ht
    · rw [max_eq_left ht, min_eq_right ((hl i hi).trans (hu i hi))]
      exact mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (hl i hi))
    rw [max_eq_right ht]
    rcases le_total (joint A w c i) (u i) with ht'|ht'
    · rw [min_eq_right ht', sub_self, zero_mul]
    rw [min_eq_left ht']
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht') (sub_nonpos.mpr (hu i hi))
  nlinarith

end Erdos677.JetRead
