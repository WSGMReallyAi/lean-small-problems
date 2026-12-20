module
public import LeanSmallProblems.BlackHoles.RotationMassArea

/-! # Momentum completion and quasi-spherical comparison -/
@[expose] public section
noncomputable section
namespace RotationRangeSlice
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem momentum {r p k l d : ℝ} {u v : E} (hr : 0 < r) (hp : 0 < p)
    (hc : p * ((l - k) / r - d) = ⟪v, u⟫ / 2) :
    -(2 * l * k + (p - 1) * k ^ 2) + (p + 1) * k ^ 2 + 2 * r * k * d =
      -(r * k * ⟪v, u⟫) / p := by
  field_simp at hc ⊢
  linarith [congrArg (fun x : ℝ => k * x) hc]

theorem kinetic (q b : ℝ) (u v : E) :
    q * ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * b * ⟪v, u⟫ =
      (q - b ^ 2) * ‖u‖ ^ 2 + ‖v - b • u‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
  ring

theorem diffusion {R m u g l : ℝ} (h : m < R) (hu : 0 < u)
    (w : ℝ) (hw : w = u * l / (2 * (R - m)) + 3 * u * g / (4 * (R - m) ^ 2)) :
    w / u = l / (2 * (R - m)) + 3 * g / (4 * (R - m) ^ 2) := by
  rw [hw]
  have ha := sub_pos.mpr h
  field_simp

theorem contact {R m a c L G t T p P : ℝ}
    (hm : m < R) (ha : 0 ≤ a) (hc : 0 ≤ c) (hL : 0 ≤ L) (hG : 0 ≤ G)
    (ht : t ≤ T) (hp : p ≤ P) :
    0 ≤ (T - t) * ((R - m) * a + c) + L / (R - m) + G + (P - p) := by
  have h₁ := sub_nonneg.mpr ht
  have h₂ := sub_nonneg.mpr hp
  have h₃ := sub_pos.mpr hm
  positivity

theorem lower_interval {B : Set ℝ} {r : ℝ} (hr : IsLUB B r) (ho : IsOpen B)
    (hd : ∀ x y : ℝ, 0 < x → x < y → y ∈ B → x ∈ B)
    {x : ℝ} (hx : 0 < x) : x ∈ B ↔ x < r := by
  constructor
  · intro hb
    obtain ⟨ε, hε, hε'⟩ := Metric.isOpen_iff.mp ho x hb
    have ha : x + ε / 2 ∈ B := by
      apply hε'
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith
    linarith [hr.1 ha]
  · intro h
    by_contra he
    apply h.not_ge
    apply hr.2
    intro y hy
    exact le_of_not_gt fun hxy => he (hd x y hx hxy hy)

end RotationRangeSlice
