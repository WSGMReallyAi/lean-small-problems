module
public import LeanSmallProblems.BlackHoles.RotationAxisDamping

/-! # Scalar direction of a concentrated line source -/
@[expose] public section
noncomputable section
namespace RotationAxisEnds

theorem size_iff {k t : ℝ} (hk : 0 < k) (ht : 0 ≤ t) :
    (1 - k) ^ 2 + k ^ 2 * t = 1 ↔ k = 2 / (1 + t) := by
  rw [eq_div_iff (by positivity : 1 + t ≠ 0)]
  constructor
  · intro h
    apply mul_left_cancel₀ hk.ne'
    linarith
  intro h
  linarith only [congrArg (fun x : ℝ => k * x) h]

theorem bound {k t b : ℝ} (ht : 0 ≤ t) (hb : t ≤ b)
    (h : k = 2 / (1 + t)) :
    2 / (1 + b) ≤ k ∧ k ≤ 2 := by
  have hp : 0 < 1 + b := by linarith
  rw [h]
  constructor
  · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  rw [div_le_iff₀ (by positivity : 0 < 1 + t)]
  linarith

theorem product {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 / (1 + x) + 2 / (1 + y) ≤ 2 ↔ 1 ≤ x * y := by
  have hx' : 0 < 1 + x := by positivity
  have hy' : 0 < 1 + y := by positivity
  field_simp
  constructor <;> intro h <;> linarith

theorem excess {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 - 2 / (1 + x) - 2 / (1 + y) =
      2 * (x * y - 1) / ((1 + x) * (1 + y)) := by
  have hx' : 0 < 1 + x := by positivity
  have hy' : 0 < 1 + y := by positivity
  field_simp
  ring

theorem reciprocal {k l p q t : ℝ} (ht : 0 < t) (hk : k = 2 / (1 + t))
    (hl : k + l = 2) (hg : k * p + l * q = 0) : q = -p / t := by
  have hp : 0 < 1 + t := by positivity
  rw [show l = 2 - k by linarith, hk] at hg
  field_simp at hg ⊢
  linarith

theorem segment {r b f : ℝ} (hr : 0 < r)
    (h : 4 * r / (1 + b) ≤ f) : 4 / (1 + b) ≤ f / r := by
  rw [le_div_iff₀ hr, div_mul_eq_mul_div]
  exact h

end RotationAxisEnds
