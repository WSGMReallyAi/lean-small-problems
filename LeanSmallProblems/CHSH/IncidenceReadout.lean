module
public import LeanSmallProblems.CHSH.IncidenceEnvelope

/-! # Two projective readouts in coordinates adapted to a full rank bipartite state -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Incidence

variable {J : Type*} [Fintype J]

/-- Quadratic form in the normalized all-ones direction. -/
def plus (Q : Form J) : ℝ := (d J)⁻¹ * Q (fun _ => 1)

theorem plus_eq (Q : Form J) : plus Q = Q (fun _ => (Real.sqrt (d J))⁻¹) := by
  have h : (fun _ : J => (Real.sqrt (d J))⁻¹) =
      (Real.sqrt (d J))⁻¹ • (fun _ : J => (1 : ℝ)) := by ext; simp
  rw [h, QuadraticMap.map_smul, smul_eq_mul, ← sq, inv_pow, Real.sq_sqrt]
  · rfl
  · unfold d; positivity

theorem plus_nonneg {Q : Form J} (hq : ∀ z, 0 ≤ Q z) : 0 ≤ plus Q := by
  rw [plus_eq]
  exact hq _

theorem plus_of_sum {A : Type*} [Fintype A] {f : A → Form J} {q : Form J}
    (h : ∀ z, ∑ a, f a z = q z) : ∑ a, plus (f a) = plus q := by
  simp only [plus, ← mul_sum, h]

variable [DecidableEq J]

def axis (j : J) : J → ℝ := fun u => if u = j then 1 else 0

theorem sum_axis : (∑ j : J, axis j) = (fun _ => (1 : ℝ)) := by
  ext i; simp [axis]

/-- The trace in the partner's orthonormal coordinate basis. -/
def weight (Q : Form J) : ℝ := ∑ j, Q (axis j)

theorem weight_sub (Q P : Form J) : weight (Q - P) = weight Q - weight P := by
  simp only [weight, sub_apply, sum_sub_distrib]

theorem weight_nonneg {Q : Form J} (hq : ∀ z, 0 ≤ Q z) : 0 ≤ weight Q :=
  sum_nonneg fun _ _ => hq _

local instance invRealTwo : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero

omit [Fintype J] [DecidableEq J] in
theorem cross_le {Q : Form J} (hq : ∀ z, 0 ≤ Q z) (x y : J → ℝ) :
    2 * QuadraticMap.associated Q x y ≤ Q x + Q y := by
  have h := hq (x - y)
  rw [← Q.associated_eq_self_apply ℝ] at h
  simp only [map_sub, LinearMap.sub_apply, Q.associated_eq_self_apply ℝ,
    QuadraticMap.associated_isSymm ℝ Q y x] at h
  unfold QuadraticMap.associated
  linarith

theorem plus_le_weight {Q : Form J} (hq : ∀ z, 0 ≤ Q z) (hd : 0 < d J) :
    plus Q ≤ weight Q := by
  have hs := sum_le_sum (s := univ) fun j _ =>
    sum_le_sum (s := univ) fun l _ => cross_le hq (axis j) (axis l)
  simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ,
    ← map_sum, ← LinearMap.map_sum₂, sum_axis] at hs
  rw [plus, inv_mul_le_iff₀ hd]
  unfold QuadraticMap.associated at hs
  rw [Q.associated_eq_self_apply ℝ] at hs
  unfold d weight
  linarith only [hs]

/-- The Gram form is positive definite and has trace one. This encodes the
state whose coefficient matrix is the positive square root of the Gram matrix. -/
structure Source (J : Type*) [Fintype J] [DecidableEq J] where
  gram : Form J
  positive : ∀ z, z ≠ 0 → 0 < gram z
  unit : weight gram = 1

theorem Source.nonneg (S : Source J) (z : J → ℝ) : 0 ≤ S.gram z := by
  by_cases hz : z = 0
  · simp [hz]
  exact (S.positive z hz).le

end CHSH.Incidence
