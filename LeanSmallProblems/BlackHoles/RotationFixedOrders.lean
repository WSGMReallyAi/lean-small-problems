module
public import LeanSmallProblems.BlackHoles.RotationRangeMass

/-! # Simultaneous horizon orders by charge selection at fixed weight -/
@[expose] public section
noncomputable section
namespace RotationFixedOrders
variable {ι : Type*}

theorem weights (k : ι → ℕ) (hk : ∀ i, 0 < k i) (p : ι → ℝ)
    (hp : ∀ i, 0 < p i) (ht : ∀ i, p i < 1) :
    ∃ c : ι → ℝ, ∀ i, 0 < c i ∧
    2 * p i * Real.exp (c i) ^ 2 = (k i : ℝ) * (k i + 1 : ℝ) := by
  let a := fun i => (k i : ℝ) * (k i + 1 : ℝ) / (2 * p i)
  refine ⟨fun i => Real.log (Real.sqrt (a i)), fun i => ?_⟩
  have h₁ : (1:ℝ) ≤ k i := by exact_mod_cast hk i
  have h₂ := hp i
  have ha : 1 < a i := by
    unfold a
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [ht i]
  have h₃ : 1 < Real.sqrt (a i) := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ a i), Real.sqrt_nonneg (a i)]
  refine ⟨Real.log_pos h₃, ?_⟩
  rw [Real.exp_log (by linarith : 0 < Real.sqrt (a i)), Real.sq_sqrt (by linarith : 0 ≤ a i)]
  unfold a
  field_simp

variable [Fintype ι]

theorem allot (k : ι → ℕ) (hk : ∀ i, 0 < k i) :
    ∃ p c : ι → ℝ, (∑ i, p i) < 1 ∧
       ∀ i, 0 < p i ∧ 0 < c i ∧
       2 * p i * Real.exp (c i) ^ 2 = (k i : ℝ) * (k i + 1 : ℝ) := by
  let p := fun _ : ι => 1 / ((Fintype.card ι : ℝ) + 2)
  have hp : ∀ i, 0 < p i := by intro i; unfold p; positivity
  have ht : ∀ i, p i < 1 := by
    intro i
    unfold p
    rw [div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  obtain ⟨c,hc⟩ := weights k hk p hp ht
  refine ⟨p,c,?_,fun i => ⟨hp i,hc i⟩⟩
  simp only [p, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  linarith

theorem fixed_pair {H γ p : ℝ} (hh : 0 < H) (hg : 0 < γ) (hp : 0 < p) (b x : ℝ) :
    let q := Real.sqrt (H ^ 2 * p * Real.exp b / (2 * γ))
    let r := Real.sqrt (H ^ 2 * p * Real.exp (-b) / (2 * γ))
    γ * (q ^ 2 * Real.exp (-x) + r ^ 2 * Real.exp x) =
    H ^ 2 * p * Real.cosh (x - b) := by
  dsimp
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.cosh_eq]
  rw [sub_eq_add_neg, Real.exp_add, neg_add, neg_neg, Real.exp_add]
  field_simp
  ring

theorem residual (H : ℝ) (p v : ι → ℝ) :
    H ^ 2 * (1 - ∑ i, p i) + ∑ i, H ^ 2 * p i * v i =
    H ^ 2 * (1 + ∑ i, p i * (v i - 1)) := by
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, mul_add, Finset.mul_sum]
  simp_rw [mul_assoc]
  ring

end RotationFixedOrders
