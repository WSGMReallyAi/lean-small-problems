module

public import LeanSmallProblems.CHSH.Operator

/-!
# A Rayleigh quotient certificate for the four-dimensional obstruction
This checks the gap starting from the squared Hamiltonian and two eigenspaces.
The explicit tensor product and reduction to these identities are in the notes.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.FourSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N W T : Op H}

/-- Turn a large second moment into an actual state, without a spectral theorem. -/
lemma rayleigh (hn : ∀ x y, ⟪N x, y⟫ = ⟪x, N y⟫)
    (w : H) (hp : 0 < ⟪w, w⟫) (h : 35 * ⟪w, w⟫ ≤ ⟪N w, N w⟫) :
    ∃ z : H, ⟪z, z⟫ = 1 ∧ 59 / 10 < |⟪z, N z⟫| := by
  by_contra! he
  have bd (x : H) : |⟪x, N x⟫| ≤ 59 / 10 * ⟪x, x⟫ := by
    by_cases hx : x = 0
    · simp [hx]
    have hx' := norm_pos_iff.mpr hx
    have hu : ⟪‖x‖⁻¹ • x, ‖x‖⁻¹ • x⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        inv_mul_cancel₀ hx'.ne', one_pow]
    have hz := he _ hu
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq, inv_pow,
      abs_mul, abs_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)] at hz
    rw [real_inner_self_eq_norm_sq, mul_comm (59 / 10)]
    exact hz
  have lo := (abs_le.mp (bd ((6 : ℝ) • w - N w))).1
  have hi := (abs_le.mp (bd ((6 : ℝ) • w + N w))).2
  simp only [map_sub, map_add, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, ← hn w (N w)] at lo hi
  linarith only [lo, hi, hp, h]

/-- T = K + L, W = Z_B Z_C. The input v is in the joint (+1,18/5) space of W,T². -/
theorem gap (hn : ∀ x y, ⟪N x, y⟫ = ⟪x, N y⟫)
    (ht : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) (hw : ∀ x y, ⟪W x, y⟫ = ⟪x, W y⟫)
    (anti : ∀ x, W (T x) = -T (W x))
    (square : ∀ x, N (N x) = (20 : ℝ) • x + (54 / 5 : ℝ) • W x + (6 : ℝ) • T x)
    (v : H) (hv : ⟪v, v⟫ = 1) (ev : W v = v) (et : T (T v) = (18 / 5 : ℝ) • v) :
    ∃ z : H, ⟪z, z⟫ = 1 ∧ 2 < (Real.sqrt 15 / 16 * ⟪z, N z⟫) ^ 2 := by
  have zero := hw v (T v)
  rw [anti, ev, inner_neg_right] at zero
  have h0 : ⟪v, T v⟫ = 0 := by linarith
  have h1 : ⟪T v, T v⟫ = 18 / 5 := by rw [ht, et, real_inner_smul_right, hv, mul_one]
  let w := (5 : ℝ) • v + T v
  have h2 : ⟪w, w⟫ = 143 / 5 := by
    simp only [w, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm v (T v), hv, h0, h1]
    norm_num
  have h3 : 35 * ⟪w, w⟫ ≤ ⟪N w, N w⟫ := by
    rw [hn, square]
    simp only [w, map_add, map_smul, anti, ev, et, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, inner_neg_right, real_inner_comm v (T v),
      hv, h0, h1]
    norm_num
  obtain ⟨z, hz, hc⟩ := rayleigh hn w (by rw [h2]; norm_num) h3
  refine ⟨z, hz, ?_⟩
  have he := pow_lt_pow_left₀ hc (by norm_num) (by decide : (2 : ℕ) ≠ 0)
  rw [sq_abs] at he
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
  linarith

end CHSH.Quantum.FourSpace
