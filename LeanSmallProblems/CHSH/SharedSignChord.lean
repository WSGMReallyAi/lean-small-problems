module
public import LeanSmallProblems.CHSH.SharedSignCommutator

/-! # A simultaneous contraction for the last chord between scalar projection sums -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.SignQuantum

open scoped RealInnerProductSpace
namespace Chord
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [Fintype I] (P : I → Event H) (x : H)

def head (b : ℝ) := x - b • total P x
def part (a c l : ℝ) (i : I) := -c • (adjust P x a i - l • total P x)

theorem sum_part (a c l : ℝ) (hl : (Fintype.card I : ℝ) * l = 1) :
    ∑ i, part P x a c l i = 0 := by
  simp only [part, ← smul_sum, sum_sub_distrib, sum_adjust, sum_const, card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    show l * (Fintype.card I : ℝ) = 1 by rw [mul_comm, hl], one_smul, sub_self, smul_zero]

theorem head_sq (b : ℝ) :
    ‖head P x b‖ ^ 2 = ‖x‖ ^ 2 - 2 * b * energy P x + b ^ 2 * ‖total P x‖ ^ 2 := by
  rw [head, norm_sub_sq_real, norm_smul_sq, real_inner_smul_right, total_inner]
  ring

theorem part_sq (a c l : ℝ) (hl : (Fintype.card I : ℝ) * l = 1) :
    ∑ i, ‖part P x a c l i‖ ^ 2 =
      c ^ 2 * ((∑ i, ‖adjust P x a i‖ ^ 2) - l * ‖total P x‖ ^ 2) := by
  simp only [part, norm_smul_sq, neg_sq, norm_sub_sq_real, real_inner_smul_right, ← mul_sum,
    sum_add_distrib, sum_sub_distrib, ← sum_inner, sum_adjust, real_inner_self_eq_norm_sq,
    sum_const, card_univ, nsmul_eq_mul]
  congr 1
  linear_combination l * ‖total P x‖ ^ 2 * hl

theorem contraction (a b c l : ℝ) (hl : (Fintype.card I : ℝ) * l = 1)
    (ha : 0 ≤ a) (hp : 2 * a * ((Fintype.card I : ℝ) - 1) ≤ 1)
    (h₁ : c ^ 2 * (1 - 2 * a) = 2 * b) (h₂ : c ^ 2 * (2 * a - l) = -(b ^ 2)) :
    ‖head P x b‖ ^ 2 + ∑ i, ‖part P x a c l i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [head_sq, part_sq P x a c l hl]
  have H := mul_le_mul_of_nonneg_left (adjust_bound P x a ha hp) (sq_nonneg c)
  linear_combination H + energy P x * h₁ + ‖total P x‖ ^ 2 * h₂

theorem orthogonal_adjust (a : ℝ) (i : I) (hi : (P i).op x = 0) :
    ⟪x,adjust P x a i⟫ = 0 := by
  simp only [adjust, hi, comm, total, map_zero, sum_const_zero, inner_sub_right,
    real_inner_smul_right, inner_zero_right, inner_zero_left, ← (P i).adj, mul_zero, sub_self]

theorem contact (a b c l u v w : ℝ) (i : I) (hi : (P i).op x = 0)
    (h : -u * b + w * c * l = v - u) :
    u * ⟪x,head P x b⟫ + w * ⟪x,part P x a c l i⟫ =
      u * ‖x‖ ^ 2 + (v - u) * energy P x := by
  rw [head, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_right, total_inner,
    part, real_inner_smul_right, inner_sub_right, orthogonal_adjust P x a i hi,
    real_inner_smul_right, total_inner, ← h]
  ring

/-- The two normalization coefficients, with l the reciprocal of the
number of projections. The second coordinate is the chord slope. -/
theorem constants {n u v w : ℝ} (hn : 1 < n) (hu : 0 < u) (hv : 0 < v)
    (hlo : (n - 1) * v ≤ n * u) (hhi : u ≤ v)
    (h : n * (n - 1) * (v ^ 2 - u ^ 2) = w ^ 2) :
    ∃ a b c l : ℝ, n * l = 1 ∧ 0 ≤ a ∧ 2 * a * (n - 1) ≤ 1 ∧
      c ^ 2 * (1 - 2 * a) = 2 * b ∧ c ^ 2 * (2 * a - l) = -(b ^ 2) ∧
      -u * b + w * c * l = v - u := by
  have hn' : 0 < n := by linarith
  have hn₁ : 0 < n - 1 := sub_pos.mpr hn
  refine ⟨(n * u - (n - 2) * v) / (2 * n * (u + v)), 1 - u / v, w / ((n - 1) * v),
    1 / n, by field_simp, div_nonneg (by linarith) (by positivity), ?_, ?_, ?_, ?_⟩
  · field_simp
    nlinarith [mul_nonneg (sq_nonneg (n - 1)) (sub_nonneg.mpr hhi), mul_pos hn₁ hv]
  · rw [div_pow, ← h]
    field_simp
    ring
  · rw [div_pow, ← h]
    field_simp
    ring
  · rw [mul_div_assoc' w w, ← sq, ← h]
    field_simp
    ring

def height (n k : ℝ) := Real.sqrt (k + (1 - k) / n)

theorem height_sq {n k : ℝ} (hn : 0 < n) (hk : 0 < k) (hk' : k ≤ 1) :
    0 < height n k ∧ n * (height n k ^ 2 - k) = 1 - k := by
  have h : 0 < k + (1 - k) / n :=
    add_pos_of_pos_of_nonneg hk (div_nonneg (sub_nonneg.mpr hk') hn.le)
  refine ⟨Real.sqrt_pos_of_pos h, ?_⟩
  rw [height, Real.sq_sqrt h.le, add_sub_cancel_left, mul_div_cancel₀ _ hn.ne']

theorem normalized {n k : ℝ} (hn : 1 < n) (hk : 0 < k) (hk' : k ≤ 1) :
    ∃ a b c l : ℝ, n * l = 1 ∧ 0 ≤ a ∧ 2 * a * (n - 1) ≤ 1 ∧
      c ^ 2 * (1 - 2 * a) = 2 * b ∧ c ^ 2 * (2 * a - l) = -(b ^ 2) ∧
      -height n k * b + Real.sqrt (1 - k) * c * l = height (n - 1) k - height n k := by
  have hn' : 0 < n := by linarith
  have hn₁ : 0 < n - 1 := sub_pos.mpr hn
  obtain ⟨hu, eu⟩ := height_sq hn' hk hk'
  obtain ⟨hv, ev⟩ := height_sq hn₁ hk hk'
  have h : n * (n - 1) * (height (n - 1) k ^ 2 - height n k ^ 2) =
      Real.sqrt (1 - k) ^ 2 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hk')]
    linear_combination n * ev - (n - 1) * eu
  apply constants hn hu hv _ _ h
  · apply le_of_sq_le_sq _ (by positivity)
    have e : (n * height n k) ^ 2 - ((n - 1) * height (n - 1) k) ^ 2 =
        1 + 2 * (n - 1) * k := by
      linear_combination n * eu - (n - 1) * ev
    nlinarith [mul_pos hn₁ hk]
  · apply le_of_sq_le_sq _ hv.le
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (h.ge.trans' (sq_nonneg _)) (mul_pos hn' hn₁))

/-- A contraction from H to H plus one copy of H per projection, expressed
through its components. The same maps work for all i and all x in ker Pᵢ. -/
theorem last_chord {k : ℝ} (hn : 1 < Fintype.card I) (hk : 0 < k) (hk' : k ≤ 1) :
    ∃ a b c l : ℝ,
      (∀ z : H, ∑ i, part P z a c l i = 0) ∧
      (∀ z : H, ‖head P z b‖ ^ 2 + ∑ i, ‖part P z a c l i‖ ^ 2 ≤ ‖z‖ ^ 2) ∧
      ∀ (z : H) (i : I), (P i).op z = 0 →
        height (Fintype.card I) k * ⟪z,head P z b⟫ +
          Real.sqrt (1 - k) * ⟪z,part P z a c l i⟫ =
          height (Fintype.card I) k * ‖z‖ ^ 2 +
          (height (Fintype.card I - 1 : ℝ) k - height (Fintype.card I) k) * energy P z := by
  have hn' : 1 < (Fintype.card I : ℝ) := by exact_mod_cast hn
  obtain ⟨a, b, c, l, hl, ha, hp, h₁, h₂, h⟩ := normalized hn' hk hk'
  exact ⟨a, b, c, l, fun z => sum_part P z a c l hl,
    fun z => contraction P z a b c l hl ha hp h₁ h₂,
    fun z i hi => contact P z a b c l _ _ _ i hi h⟩

end Chord

end CHSH.Quantum.Shared.SignQuantum
