module
public import LeanSmallProblems.BlackHoles.RotationFixedMass

/-! # Dual kinetic energy with twist and local contact inequalities -/
@[expose] public section
noncomputable section
namespace RotationJetTwist
open scoped RealInnerProductSpace

theorem legendre {a : ℝ} (ha : 0 < a) (p v : ℝ) :
    p * v - a * v ^ 2 = p ^ 2 / (4 * a) - a * (v - p / (2 * a)) ^ 2 := by
  field_simp
  ring

theorem coupled {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p q u v t : ℝ) :
    p * u + q * v - (a * u ^ 2 + b * (v - t * u) ^ 2) =
      (p + t * q) ^ 2 / (4 * a) + q ^ 2 / (4 * b) -
        a * (u - (p + t * q) / (2 * a)) ^ 2 -
        b * (v - t * u - q / (2 * b)) ^ 2 := by
  linarith [legendre ha (p + t * q) u, legendre hb q (v - t * u)]

theorem twist_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p q u v t : ℝ) :
    p * u + q * v - (a * u ^ 2 + b * (v - t * u) ^ 2) ≤
      (p + t * q) ^ 2 / (4 * a) + q ^ 2 / (4 * b) := by
  rw [coupled ha hb]
  exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))

theorem twist_optimal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p q t : ℝ) :
    ∃ u v : ℝ, p * u + q * v - (a * u ^ 2 + b * (v - t * u) ^ 2) =
      (p + t * q) ^ 2 / (4 * a) + q ^ 2 / (4 * b) := by
  let u := (p + t * q) / (2 * a)
  exact ⟨u,t * u + q / (2 * b),by rw [coupled ha hb]; unfold u; ring⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem dual {a : ℝ} (ha : 0 < a) (p u : E) :
    ⟪p, u⟫ - a * ‖u‖ ^ 2 =
    ‖p‖ ^ 2 / (4 * a) - a * ‖u - (1 / (2 * a)) • p‖ ^ 2 := by
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm u p,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp
  ring

theorem upper {a r V : ℝ} (ha : 0 < a) (p : E)
    (hall : ∀ u, r + ⟪p, u⟫ ≤ a * ‖u‖ ^ 2 + V) :
    r + ‖p‖ ^ 2 / (4 * a) - V ≤ 0 := by
  let u := (1 / (2 * a)) • p
  have hd := dual ha p u
  rw [show u - (1 / (2 * a)) • p = 0 from sub_self _, norm_zero] at hd
  linarith [hall u]

theorem lower {a r V : ℝ} (ha : 0 < a) {p u : E}
    (hone : a * ‖u‖ ^ 2 + V ≤ r + ⟪p, u⟫) :
    0 ≤ r + ‖p‖ ^ 2 / (4 * a) - V := by
  have he := dual ha p u
  linarith [mul_nonneg ha.le (sq_nonneg ‖u - (1 / (2 * a)) • p‖)]

end RotationJetTwist
