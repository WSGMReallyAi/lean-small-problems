module

public import LeanSmallProblems.CHSH.SpinTrial

/-! # From four physical tests to a quadratic form on arbitrary vectors -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Tilt
open Spin Contact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u v p q : E} {β : ℝ} {G : E →ₗ[ℝ] Op H}

lemma trial [FiniteDimensional ℝ E]
    (unit : ∀ j, ⟪four u v p q j, four u v p q j⟫ = 1)
    (pass : Pass u v p q) (hb : 0 < β) (hb' : β ≤ 1)
    (fr : ∀ x, energy u v x + β * energy p q x ≤ ‖x‖ ^ 2)
    (g : Rank.Clifford G) (w : Space H)
    (a b c d l m r s : ℝ) :
    signal G w true u a l + signal G w true v b m +
      β * (signal G w false p c r + signal G w false q d s) ≤
      (1 + (a ^ 2 + l ^ 2 + b ^ 2 + m ^ 2 +
        β * (c ^ 2 + r ^ 2 + d ^ 2 + s ^ 2)) / 2) * ⟪w, w⟫ := by
  by_cases h : w = 0
  · simp [h, signal]
  have hw : ⟪‖w‖⁻¹ • w, ‖w‖⁻¹ • w⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h), one_pow]
  have t := trial_unit unit pass hb hb' fr g _ hw (four a b c d) (four l m r s)
  have e (i : Bool) (n : E) (z x : ℝ) :
      signal G (‖w‖⁻¹ • w) i n z x = (‖w‖ ^ 2)⁻¹ * signal G w i n z x := by
    rw [signal, signal, map_smul, map_smul, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, ← sq, inv_pow]
  simp only [four, ite_true, Bool.false_eq_true, ite_false, e] at t
  rw [real_inner_self_eq_norm_sq]
  have h0 := norm_ne_zero_iff.mpr h
  field_simp at t
  linarith only [t]

lemma left_signal (g : Rank.Clifford G) (a : E) (v x z y : H) (l m : ℝ) :
    signal G (pair (pair v x) (pair z y)) true a l m =
      l * (⟪G a v, v⟫ + ⟪G a x, x⟫ - ⟪G a z, z⟫ - ⟪G a y, y⟫) +
      2 * m * (⟪x, G a y⟫ + ⟪z, G a v⟫) := by
  simp only [signal, pulse, ite_true, lift_apply, pauli_apply, fst, snd,
    dot (H := D H), inner_add_right, inner_sub_right, real_inner_smul_right]
  simp only [dot (H := H), fst, snd]
  rw [g.sym a x y, g.sym a z v, real_inner_comm z (G a v), real_inner_comm x (G a y),
    real_inner_comm (G a v) z, real_inner_comm (G a y) x]
  ring

lemma right_signal (g : Rank.Clifford G) (a : E) (v x z y : H) (l m : ℝ) :
    signal G (pair (pair v x) (pair z y)) false a l m =
      l * (⟪G a v, v⟫ - ⟪G a x, x⟫ + ⟪G a z, z⟫ - ⟪G a y, y⟫) +
      2 * m * (⟪x, G a v⟫ + ⟪z, G a y⟫) := by
  simp only [signal, pulse, Bool.false_eq_true, ite_false, lift_apply, pauli_apply, fst, snd,
    dot (H := D H), dot (H := H), inner_add_right, inner_sub_right, real_inner_smul_right]
  rw [g.sym a x v, g.sym a z y, real_inner_comm x (G a v), real_inner_comm z (G a y),
    real_inner_comm (G a v) x, real_inner_comm (G a y) z]
  ring

def col (u v : E) (a b : ℝ) := (a / 2) • u + (b / 2) • v

set_option maxHeartbeats 1000000 in
-- Expanding four bilinear forms produces a large polynomial identity.
/-- Collect the four bilinear forms and the two quadratic tilt costs. -/
lemma collect [FiniteDimensional ℝ E]
    (unit : ∀ j, ⟪four u v p q j, four u v p q j⟫ = 1)
    (pass : Pass u v p q) (hb : 0 < β) (hb' : β ≤ 1)
    (fr : ∀ x, energy u v x + β * energy p q x ≤ ‖x‖ ^ 2)
    (g : Rank.Clifford G) (a b c d l m r s : ℝ)
    (top : a ^ 2 + b ^ 2 + β * (c ^ 2 + d ^ 2) = 2)
    (cost : l ^ 2 + m ^ 2 = 2) :
    let L := col u v a b
    let R := β • col p q c d
    Bound (G (L + R)) (G (L - R)) (G (col u v l m)) (G (β • col p q r s))
      (β * (r ^ 2 + s ^ 2) / 2) := by
  intro L R w x z y t h
  have f := trial unit pass hb hb' fr g (pair (pair w x) (pair z y))
    a b c d (t * l) (t * m) (h * r) (h * s)
  rw [left_signal g, left_signal g, right_signal g, right_signal g,
    dot, fst, snd, dot, dot, fst, snd, fst, snd] at f
  simp only [Form, L, R, col, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, inner_add_left, inner_sub_left,
    real_inner_smul_left, inner_add_right, real_inner_smul_right]
  let N := ⟪w, w⟫ + ⟪x, x⟫ + ⟪z, z⟫ + ⟪y, y⟫
  have htop := congrArg (fun a => a * N) top
  have hcost := congrArg (fun a => a * t ^ 2 * N) cost
  unfold N at htop hcost
  linarith only [htop, hcost, f]

end CHSH.Quantum.Tilt
