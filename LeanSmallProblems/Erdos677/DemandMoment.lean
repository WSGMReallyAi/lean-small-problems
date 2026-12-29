module

public import Mathlib

/-!
# 两侧容量给出的位移矩界
-/

@[expose] public section
namespace Erdos677.DemandMoment
open Finset Real
noncomputable section

variable {ι : Type*} {S : Finset ι} {w R C : ι → ℝ} {X D : ℝ}

theorem weighted (S : Finset ι) (w : ι → ℝ) (u : ι → ι → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, (w j - w i) * u i j) =
      ∑ i ∈ S, w i * ((∑ j ∈ S, u j i) - ∑ j ∈ S, u i j) := by
  simp only [sub_mul, mul_sub, mul_sum, sum_sub_distrib]
  rw [sum_comm (f := fun i j => w j * u i j)]

lemma one_side (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ D)
    (hr : ∀ i ∈ S, R i ≤ X) (hc : ∀ i ∈ S, C i ≤ X) :
    (∑ i ∈ S, w i * (C i - R i)) ≤ D * ∑ i ∈ S, (X - R i) := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  exact (mul_le_mul_of_nonneg_left (sub_le_sub (hc i hi) (le_refl (R i))) (hw i hi).1).trans
    (mul_le_mul_of_nonneg_right (hw i hi).2 (sub_nonneg.mpr (hr i hi)))

theorem both (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ D)
    (hr : ∀ i ∈ S, R i ≤ X) (hc : ∀ i ∈ S, C i ≤ X)
    (he : ∑ i ∈ S, R i = ∑ i ∈ S, C i) :
    |∑ i ∈ S, w i * (C i - R i)| ≤ D * (S.card * X - ∑ i ∈ S, R i) := by
  have h₁ := one_side hw hr hc
  have h₂ := one_side hw hc hr
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h₁
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← he] at h₂
  apply abs_le.mpr
  refine ⟨neg_le.mpr ?_, h₁⟩
  rw [← sum_neg_distrib]
  simp only [← mul_neg, neg_sub]
  exact h₂

theorem bound (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ D)
    {u : ι → ι → ℝ} (hr : ∀ i ∈ S, ∑ j ∈ S, u i j ≤ X)
    (hc : ∀ i ∈ S, ∑ j ∈ S, u j i ≤ X) :
    |∑ i ∈ S, ∑ j ∈ S, (w j - w i) * u i j| ≤
      D * (S.card * X - ∑ i ∈ S, ∑ j ∈ S, u i j) := by
  rw [weighted]
  exact both hw hr hc sum_comm

theorem capacity (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ D)
    {u : ι → ι → ℝ} (hp : ∀ i ∈ S, ∀ j ∈ S, 0 < u i j)
    (hr : ∀ i ∈ S, ∏ j ∈ S, u i j ≤ X)
    (hc : ∀ i ∈ S, ∏ j ∈ S, u j i ≤ X) :
    |∑ i ∈ S, ∑ j ∈ S, (w j - w i) * log (u i j)| ≤
      D * (S.card * log X - log (∏ i ∈ S, ∏ j ∈ S, u i j)) := by
  rw [Real.log_prod (fun i hi => (prod_pos (hp i hi)).ne')]
  have eq : (∑ i ∈ S, log (∏ j ∈ S, u i j)) =
      ∑ i ∈ S, ∑ j ∈ S, log (u i j) :=
    sum_congr rfl fun i hi => Real.log_prod fun j hj => (hp i hi j hj).ne'
  rw [eq]
  apply bound hw
  · intro i hi
    rw [← Real.log_prod (fun j hj => (hp i hi j hj).ne')]
    exact log_le_log (prod_pos (hp i hi)) (hr i hi)
  · intro i hi
    rw [← Real.log_prod (fun j hj => (hp j hj i hi).ne')]
    exact log_le_log (prod_pos fun j hj => hp j hj i hi) (hc i hi)

end
end Erdos677.DemandMoment
