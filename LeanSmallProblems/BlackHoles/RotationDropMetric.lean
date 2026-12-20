module
public import LeanSmallProblems.BlackHoles.RotationDropGram

/-! # Two contractions onto the retained fields -/
@[expose] public section
noncomputable section
namespace RotationDropMetric

theorem squeeze {a b x y E : ℝ} (hb : 0 < b) (hy : y ^ 2 ≤ b * E) :
    (a * x + y) ^ 2 ≤ (a ^ 2 + b) * (x ^ 2 + E) := by
  apply le_of_mul_le_mul_left _ hb
  linarith only [sq_nonneg (b * x - a * y),
    mul_le_mul_of_nonneg_left hy (show 0 ≤ a ^ 2 + b by positivity)]

theorem radial {d r v s : ℝ} (hd : 0 < d) (hv : v ^ 2 ≤ 3 * d ^ 2 * s ^ 2) :
    (r + v) ^ 2 ≤ (d + 3 * d ^ 2) * (r ^ 2 / d + s ^ 2) := by
  field_simp
  apply le_of_mul_le_mul_left _ (show 0 < 3 * d by positivity)
  nlinarith only [sq_nonneg (3 * d * r - v), hv, mul_le_mul_of_nonneg_left hv hd.le]

def base (d l r v : ℝ) := ((2 + d) * l + r + v) / (2 * (1 + d))

theorem flat {d l r v s : ℝ} (hd : 0 < d) (hv : v ^ 2 ≤ 3 * d ^ 2 * s ^ 2) :
    4 * (1 + d) ^ 2 * base d l r v ^ 2 ≤
    (4 * (1 + d) ^ 2 - 3 * d) * (l ^ 2 + (r ^ 2 / d + s ^ 2)) := by
  have H := squeeze (x := l) (a := 2 + d) (by positivity) (radial (r := r) hd hv)
  rw [show (2 + d) ^ 2 + (d + 3 * d ^ 2) = 4 * (1 + d) ^ 2 - 3 * d by ring,
    ← add_assoc] at H
  unfold base
  field_simp at H ⊢
  linarith only [H]

theorem twist {d : ℝ} (hd : 0 < d) (z c : ℝ) :
    (z + c) ^ 2 / (1 + d) ≤ z ^ 2 + c ^ 2 / d := by
  field_simp
  linarith only [sq_nonneg (d * z - c)]

theorem weighted {d l r v s z c e : ℝ} (hd : 0 < d) (hv : v ^ 2 ≤ 3 * d ^ 2 * s ^ 2)
    (h : r ^ 2 + c ^ 2 ≤ d * e) :
    base d l r v ^ 2 + (z + c) ^ 2 / (1 + d) +
      3 * d / (4 * (1 + d) ^ 2) * (l ^ 2 + (r ^ 2 / d + s ^ 2)) ≤
      l ^ 2 + s ^ 2 + z ^ 2 + e := by
  have H := flat (l := l) hd (r := r) hv
  have h₁ : r ^ 2 / d + c ^ 2 / d ≤ e := by
    rw [← add_div, div_le_iff₀ hd, mul_comm e]
    exact h
  have h₂ : base d l r v ^ 2 + 3 * d / (4 * (1 + d) ^ 2) *
      (l ^ 2 + (r ^ 2 / d + s ^ 2)) ≤ l ^ 2 + (r ^ 2 / d + s ^ 2) := by
    rw [div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    linarith only [H]
  linarith only [h₁,h₂,twist hd z c]

theorem scalar_gap {d l z r c e : ℝ} (hd : 0 < d)
    (h : r ^ 2 + c ^ 2 ≤ d * e) :
    ((l + r) ^ 2 + (z + c) ^ 2) / (1 + d) ^ 2 ≤ l ^ 2 + z ^ 2 + e / (2 + d) := by
  field_simp
  apply le_of_mul_le_mul_left _ hd
  linarith only [sq_nonneg (d * (2 + d) * l - r), sq_nonneg (d * (2 + d) * z - c),
    mul_le_mul_of_nonneg_left h (sq_nonneg (1 + d))]

theorem strict {d l z r c e E : ℝ} (hd : 0 < d) (he : 0 < E) (h₀ : e ≤ 2 * E)
    (h : r ^ 2 + c ^ 2 ≤ d * e) :
    ((l + r) ^ 2 + (z + c) ^ 2) / (1 + d) ^ 2 < l ^ 2 + z ^ 2 + E := by
  apply lt_of_le_of_lt (scalar_gap hd h)
  apply add_lt_add_right
  rw [div_lt_iff₀ (by positivity)]
  linarith [mul_pos hd he]

end RotationDropMetric
