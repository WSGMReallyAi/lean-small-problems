module
public import LeanSmallProblems.BlackHoles.RotationFloorReset

/-! # A future convolution has finite total mass
See notes/rotation-critical.md for the radial hypotheses and analytic steps.
-/
@[expose] public section
noncomputable section
namespace RotationFloorDiscount
open Set Real Finset

/-- F is nondecreasing and 1-Lipschitz in the common parameter. -/
theorem transfer {F G n u : ℝ} (pf : 0 ≤ F) (lip : G - F ≤ u - n)
    (_ord : n ≤ u) :
    exp (-F / 2) * exp (-(u - n) / 16) ≤
      exp (-G / 32) * exp (-(u - n) / 32) := by
  rw [← exp_add, ← exp_add, exp_le_exp]
  linarith

theorem bin {F G n u m : ℝ} (pf : 0 ≤ F) (lip : G ≤ F + max (u - n) 0)
    (left : n - 1 + m ≤ u) (_pm : 0 ≤ m) :
    exp (-F / 2) * exp (-(u - n) / 16) ≤
      exp (1 / 16) * exp (-m / 32) * exp (-G / 32) := by
  rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  rcases le_total n u with h|h
  · rw [max_eq_left (by linarith : 0 ≤ u - n)] at lip
    linarith
  · rw [max_eq_right (by linarith : u - n ≤ 0)] at lip
    linarith

theorem primitive {E F : ℕ → ℝ} (ne : ∀ n, 0 ≤ E n)
    (bd : ∀ n, E n ≤ 32 * (exp (-F n / 32) - exp (-F (n + 1) / 32))) :
    Summable E := by
  apply summable_of_sum_range_le ne (c := 32 * exp (-F 0 / 32))
  intro n
  apply le_trans (sum_le_sum (s := range n) fun i _ => bd i)
  rw [← Finset.mul_sum, sum_range_sub' (fun i => exp (-F i / 32))]
  linarith [exp_pos (-F n / 32)]

theorem future {E : ℕ → ℝ} {r : ℝ} (pr : 0 ≤ r) (ur : r < 1)
    (pe : ∀ n, 0 ≤ E n) (se : Summable E) :
    Summable (fun n : ℕ => ∑' m : ℕ, r ^ m * E (n + m)) := by
  have product := (summable_geometric_of_lt_one pr ur).mul_of_nonneg se
    (fun _ => pow_nonneg pr _) pe
  let f : ℕ × ℕ → ℕ × ℕ := fun x => (x.2, x.1 + x.2)
  have hf : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp [f] at h ⊢
    omega
  have s : Summable (fun x : ℕ × ℕ => r ^ x.2 * E (x.1 + x.2)) :=
    product.comp_injective hf
  exact ((summable_prod_of_nonneg (fun x => mul_nonneg (pow_nonneg pr _) (pe _))).1 s).2

theorem decay : 0 < exp (-(1 : ℝ) / 32) ∧ exp (-(1 : ℝ) / 32) < 1 :=
  ⟨exp_pos _, exp_lt_one_iff.mpr (by norm_num)⟩

end RotationFloorDiscount
