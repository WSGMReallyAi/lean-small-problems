module
public import LeanSmallProblems.BlackHoles.RotationLensTest

/-! # Newton weighted dual estimates on a ball -/
@[expose] public section
noncomputable section
namespace RotationScaleDual

def factor (a : ℝ) := 1 + a ^ 2 / (a + 1)

theorem one_le {a : ℝ} (ha : 0 ≤ a) : 1 ≤ factor a := by
  unfold factor
  exact le_add_of_nonneg_right (by positivity)

theorem dual {a e c l f : ℝ} (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hf : 0 ≤ f) (hl : (a + 1) * l ≤ a ^ 2 * e)
    (hp : (e + c) ^ 2 ≤ f * (e + 2 * c + l)) :
    e ≤ factor a * f := by
  have hk := one_le ha
  have hk' : l + e ≤ factor a * e := by
    unfold factor
    have : 0 < a + 1 := by positivity
    field_simp
    linarith
  by_contra! h
  have hr : 0 < e := lt_of_le_of_lt (mul_nonneg (by linarith) hf) h
  have hm : f < e := lt_of_le_of_lt (by nlinarith) h
  linarith only [hp, mul_le_mul_of_nonneg_left hk' hf, mul_lt_mul_of_pos_right h hr,
    mul_le_mul_of_nonneg_left hm.le hc, sq_nonneg c]

theorem three : factor 1 = 3 / 2 := by norm_num [factor]

/-- A plateau with uniformly bounded edge costs forces this constant. -/
theorem sharp {a k b : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 < t →
      (a + 1) * t ≤ k * ((a + 1) ^ 2 / (a + 1 + a ^ 2) * t + b)) :
    factor a ≤ k := by
  let m := a + 1 - k * ((a + 1) ^ 2 / (a + 1 + a ^ 2))
  have hm : m ≤ 0 := by
    by_contra! hp
    let t := (|k * b| + 1) / m
    have ht : 0 < t := by unfold t; positivity
    have hh : t * m = |k * b| + 1 := div_mul_cancel₀ _ hp.ne'
    unfold m at hh
    linarith only [hh, h t ht, le_abs_self (k * b)]
  have h₁ : 0 < a + 1 := by positivity
  have h₂ : 0 < a + 1 + a ^ 2 := by positivity
  unfold m at hm
  unfold factor
  field_simp at hm ⊢
  nlinarith only [hm, ha]

theorem perturb {x y c t : ℝ} (ht : c * t < 1)
    (h : x ≤ c * (y + t * x)) : x ≤ c * y / (1 - c * t) := by
  rw [le_div_iff₀ (by linarith : 0 < 1 - c * t)]
  linarith

theorem lower {i f c k b : ℝ}
    (h : i ≤ c + k * (b * f)) (hi : 2 * c < i) :
    i < 2 * k * b * f := by
  linarith

end RotationScaleDual
