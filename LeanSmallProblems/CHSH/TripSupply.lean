module
public import LeanSmallProblems.CHSH.TripPlan

/-! # Realizing two lower profiles simultaneously with fixed observables -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.W

open scoped RealInnerProductSpace
open CHSH.Quantum Centered.Bundle
set_option synthInstance.maxSize 4096
variable {I : Type*} {n : I → Vec} {p u v : ℝ}

def left0 (u v : ℝ) := v * (u + v) / S u v
def right0 (u v : ℝ) := u * (u + v) / S u v

theorem left0_id (h : 0 < S u v) : left0 u v * S u v = v * (u + v) :=
  div_mul_cancel₀ _ h.ne'

theorem right0_id (h : 0 < S u v) : right0 u v * S u v = u * (u + v) :=
  div_mul_cancel₀ _ h.ne'

theorem readout (h : 0 < S u v) {m : Vec} (hm : ⟪m, m⟫ = 1)
    (k : Features) (U : Vec → Op Space) (s l : ℝ) (hl : l ≤ 1)
    (hr : ∀ z a, ⟪ref a (raw u v z), U a (raw u v z)⟫ =
      2 * l * S u v * ⟪a, a⟫ + 2 * z * s * spread a - z ^ 2 * Z a ^ 2) :
    l * cost u v k + 2 * s * ⟪k, feature m⟫ - 2 * ⟪k, k⟫ ≤
      cost u v k * ⟪device u v k, alice m (act (fun i => U (axes m i)) (device u v k))⟫ := by
  rw [← (pair_plan hm hm).ha.symm, device, map_smul, map_smul, real_inner_smul_left,
    real_inner_smul_right, ← mul_assoc (Real.sqrt _)⁻¹, ← sq, inv_pow,
    Real.sq_sqrt (cost_pos h k).le, ← mul_assoc, mul_inv_cancel₀ (cost_pos h k).ne', one_mul]
  rw [cost, feature_dot, feature_dot, alice, PiLp.inner_apply]
  change _ ≤ ∑ i, ⟪ref (axes m i) (raw u v (k i)), U (axes m i) (raw u v (k i))⟫
  have aux (i) : l * (k i * k i) + 2 * s * (k i * feature m i) - 2 * (k i * k i) ≤
      2 * k i * s * spread (axes m i) - k i ^ 2 * Z (axes m i) ^ 2 := by
    have e := (axes_gram m m i).trans hm
    rw [dot_vec] at e
    rw [feature_eval]
    have z : Z (axes m i) ^ 2 ≤ 1 := by
      linarith only [e, sq_nonneg (X (axes m i)), sq_nonneg (Y (axes m i))]
    linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (k i)),
      mul_le_mul_of_nonneg_left z (sq_nonneg (k i))]
  have s1 := sum_le_sum (s := univ) (fun i _ => aux i)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, hr, axes_gram,
    hm, mul_one, sum_const, card_univ, Axis, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at s1 ⊢
  linarith only [s1]

theorem supply (h : 0 < S u v) (hn : ∀ i, ⟪n i, n i⟫ = 1)
    (k : Features) (i : I) :
    let G := model hn h k
    (left0 u v * cost u v k + 2 * u * ⟪k, feature (n i)⟫ - 2 * ⟪k, k⟫ ≤
      cost u v k * G.left G.state i) ∧
    (right0 u v * cost u v k + 2 * v * ⟪k, feature (n i)⟫ - 2 * ⟪k, k⟫ ≤
      cost u v k * G.right G.state i) := by
  constructor
  · apply readout h (hn i) k bob u (left0 u v)
    · rw [left0, div_le_iff₀ h, S]
      linarith only [sq_nonneg u]
    intro z m
    rw [raw_left]
    linarith only [congrArg (fun a => 2 * a * ⟪m, m⟫) (left0_id h)]
  · apply readout h (hn i) k carol v (right0 u v)
    · rw [right0, div_le_iff₀ h, S]
      linarith only [sq_nonneg v]
    intro z m
    rw [raw_right]
    linarith only [congrArg (fun a => 2 * a * ⟪m, m⟫) (right0_id h)]

end CHSH.Trip.W
