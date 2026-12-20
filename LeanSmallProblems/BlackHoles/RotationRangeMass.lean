module
public import LeanSmallProblems.BlackHoles.RotationMassArea

/-! # A calibrated mass inequality and a tail bound without convexity -/
@[expose] public section
noncomputable section
namespace RotationRangeMass
open Set
open scoped RealInnerProductSpace

theorem radius {R f z m : ℝ} (hR : 0 < R) (he : f ^ 2 = 1 - m / R)
    (hz : z = 2 * R * (1 - f)) : m = z - z ^ 2 / (4 * R) := by
  rw [hz]
  field_simp
  field_simp at he
  linarith only [he]

theorem rate {m z : ℝ → ℝ} {R d : ℝ} (hr : 0 < R)
    (hz : HasDerivAt z d R) (he : m = fun x => z x - z x ^ 2 / (4 * x)) :
    HasDerivAt m ((1 - z R / (2 * R)) * d + z R ^ 2 / (4 * R ^ 2)) R := by
  rw [he]
  convert hz.sub ((hz.pow 2).div ((hasDerivAt_id' R).const_mul 4)
    (by change 4 * R ≠ 0; positivity)) using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, Pi.pow_apply]
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem calibrate {R f d z w v : ℝ} {b u : E} (hr : 0 < R)
    (hm : f * d + z ^ 2 / (4 * R ^ 2) = R ^ 2 * f ^ 2 * ‖u‖ ^ 2 / 4 + v / R ^ 2) :
    f * (d - ⟪b, u⟫) + (z + w) * (z - w) / (4 * R ^ 2) =
    ‖(R * f / 2) • u - R⁻¹ • b‖ ^ 2 + (4 * v - w ^ 2 - 4 * ‖b‖ ^ 2) / (4 * R ^ 2) := by
  rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, real_inner_comm u b,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  field_simp at hm ⊢
  linarith

theorem lower {R f d z w v : ℝ} {b u : E} (hr : 0 < R)
    (hm : f * d + z ^ 2 / (4 * R ^ 2) = R ^ 2 * f ^ 2 * ‖u‖ ^ 2 / 4 + v / R ^ 2)
    (hv : w ^ 2 + 4 * ‖b‖ ^ 2 ≤ 4 * v) :
    0 ≤ f * (d - ⟪b, u⟫) + (z + w) * (z - w) / (4 * R ^ 2) := by
  rw [calibrate hr hm]
  exact add_nonneg (sq_nonneg _) (div_nonneg (by linarith) (by positivity))

theorem horizon {H w v : ℝ} (hH : 0 < H) (he : v < H ^ 2)
    (hw : w ^ 2 ≤ 4 * v) : w < 2 * H := by nlinarith

theorem tail {h t v s : ℝ} (he : t ^ 2 + s = h ^ 2 + 4 * v)
    (hs : 0 ≤ s) : -2 * v + h * (t - h) ≤ 0 := by nlinarith [sq_nonneg (t - h)]

theorem decay {h : ℝ} {t v : ℝ → ℝ}
    (hd : ∀ y ≥ 0, HasDerivAt t (-2 * v y) y)
    (ht : ∀ y ≥ 0, -2 * v y + h * (t y - h) ≤ 0)
    {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (h * y) * (t y - h) ≤ t 0 - h := by
  let F := fun x => Real.exp (h * x) * (t x - h)
  have d (x : ℝ) (hx : 0 ≤ x) : HasDerivAt F
      (Real.exp (h * x) * (-2 * v x + h * (t x - h))) x := by
    convert ((((hasDerivAt_id' x).const_mul h).exp).mul ((hd x hx).sub_const h)) using 1
    ring
  have hm : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun x hx => (d x hx).continuousAt.continuousWithinAt)
      (fun x hx => (d x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have hh : 0 ≤ x := interior_subset hx
    rw [(d x hh).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (ht x hh)
  simpa [F] using hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) hy hy

theorem action {M h I x : ℝ} (hh : 0 < h) (hi : I = M - h - h * x / 2)
    (hx : 0 ≤ x) : I ≤ M ∧ M - I = h * (1 + x / 2) := by
  constructor <;> nlinarith

end RotationRangeMass
