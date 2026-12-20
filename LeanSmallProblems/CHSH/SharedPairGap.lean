module
public import LeanSmallProblems.CHSH.SharedPairSlack

/-! # Scalar gap estimates for matched groups and common radii -/
@[expose] public section
noncomputable section
namespace CHSH.Quantum.Shared.Pairs

/-- Interpolate the costs at a tie and at a vanishing smaller norm. -/
lemma chord {p q z : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ord : q ≤ p)
    (hz : 0 ≤ z) (eq : p ^ 2 + q ^ 2 = 2 * z ^ 2) :
    z ≤ (p + q) / 2 + (Real.sqrt 2 - 1) * (p - q) / 2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h1 : 1 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have key : 0 ≤ (Real.sqrt 2 - 1) * q * (p - q) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) hq) (sub_nonneg.mpr ord)
  apply (sq_le_sq₀ hz (by have := sub_nonneg.mpr ord; have := sub_nonneg.mpr h1; positivity)).mp
  have e : ((p + q) / 2 + (Real.sqrt 2 - 1) * (p - q) / 2) ^ 2 - z ^ 2 =
      (Real.sqrt 2 - 1) * q * (p - q) := by
    linear_combination (p - q) ^ 2 / 4 * h + eq / 2
  linarith

lemma split_gap {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x + y ≤ 1)
    (hz : 0 ≤ z) (eq : z ^ 2 = x ^ 2 + y ^ 2) :
    (x + y)/Real.sqrt 2 + (x - y) ^ 2 / 4 ≤ z := by
  let a := (x + y)/Real.sqrt 2
  have h : a ^ 2 = (x + y) ^ 2 / 2 := by
    unfold a; rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : z + a ≤ 2 := by
    have z1 : z ≤ 1 := by nlinarith [mul_nonneg hx hy]
    have a1 : a ≤ 1 := by nlinarith [sq_nonneg (x - y)]
    linarith
  have hd : 0 ≤ z - a := by nlinarith [sq_nonneg (x - y)]
  change a + _ ≤ z
  nlinarith [mul_nonneg hd (sub_nonneg.mpr hb)]

theorem edge_gap {p q x y ω : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x + y ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ord : q ≤ p)
    (eq : p ^ 2 + q ^ 2 = 2 * (x ^ 2 + y ^ 2)) :
    (x + y)/Real.sqrt 2 + (x - y) ^ 2 / 4 + (ω - (Real.sqrt 2 - 1)) * (p - q) / 2 ≤
      (p + q) / 2 + ω*(p - q) / 2 := by
  have he := Real.sq_sqrt (show 0 ≤ x ^ 2 + y ^ 2 by positivity)
  have h := chord hp hq ord (Real.sqrt_nonneg (x ^ 2 + y ^ 2)) (by rw [he,eq])
  linarith [split_gap hx hy hs (Real.sqrt_nonneg _) he]

/-- Inverting the uniform latitude constraint, in the range above
the level at which the extra leaf requirement starts. -/
theorem latitude_root {b c t : ℝ} (hb : 1 ≤ b) (hc : 0 < c) (ht : 0 ≤ b * t - b + 1)
    (ht1 : t ≤ 1) (ht0 : 0 ≤ t) :
    b * t - b + 1 ≤ c * Real.sqrt (1 - t ^ 2) ↔
      t ≤ (b * (b - 1) + c*Real.sqrt (2 * b - 1 + c ^ 2)) / (b ^ 2 + c ^ 2) := by
  have hd : 0 < b ^ 2 + c ^ 2 := by positivity
  have hu : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hv : 0 ≤ 2 * b - 1 + c ^ 2 := by nlinarith
  rw [le_div_iff₀ hd,← sub_le_iff_le_add',← sq_le_sq₀ ht (by positivity),
    mul_pow,Real.sq_sqrt hu]
  have hp : 0 ≤ t * (b ^ 2 + c ^ 2) - b * (b - 1) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ b) ht,mul_nonneg ht0 (sq_nonneg c)]
  rw [← sq_le_sq₀ hp (by positivity),mul_pow,Real.sq_sqrt hv]
  have id : (t * (b ^ 2 + c ^ 2) - b * (b - 1)) ^ 2 - c ^ 2 * (2 * b - 1 + c ^ 2) =
      (b ^ 2 + c ^ 2) * ((b * t - b + 1) ^ 2 - c ^ 2 * (1 - t ^ 2)) := by ring
  rw [← sub_nonpos,← sub_nonpos (a := (t * (b ^ 2 + c ^ 2) - b * (b - 1)) ^ 2),id]
  constructor
  · intro h; exact mul_nonpos_of_nonneg_of_nonpos hd.le h
  · intro h; by_contra! e; exact (mul_pos hd e).not_ge h

end CHSH.Quantum.Shared.Pairs
