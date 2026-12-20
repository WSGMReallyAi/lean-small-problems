module
public import LeanSmallProblems.BlackHoles.RotationMassArea

/-! # Product gauge sectors, cancellation and finite-action tails -/
@[expose] public section
noncomputable section
namespace RotationDomainLift

variable {ι : Type*} [Fintype ι]

theorem copies (w a : ι → ℝ) (h : ∑ i, w i = 1) (ha : ∑ i, w i * a i = 0)
    (x y : ℝ) : (∑ i, w i * x) = x ∧ (∑ i, w i * a i * y) = 0 := by
  simp only [← Finset.sum_mul, h, ha, one_mul, zero_mul, and_self]

theorem transverse (w v : ι → ℝ) (h : ∑ i, w i = 1) (hv : ∑ i, w i * v i = 0)
    (x : ℝ) : (∑ i, w i * (x + v i) ^ 2) = x ^ 2 + ∑ i, w i * v i ^ 2 := by
  calc
    _ = ∑ i, (w i * x ^ 2 + w i * v i * (2 * x) + w i * v i ^ 2) :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, h, hv]; ring

theorem bracket (x y t : ℝ) : t * x + t ^ 2 * y - t * (x + y) = t * (t - 1) * y := by ring

theorem no_scale {x y t : ℝ} (hy : y ≠ 0) (h : t * x + t ^ 2 * y = t * (x + y)) :
    t = 0 ∨ t = 1 := by
  have g := bracket x y t
  rw [h, sub_self, eq_comm, mul_eq_zero, mul_eq_zero, sub_eq_zero] at g
  exact g.resolve_right hy

theorem tail {a u r : ℝ} (hk : 0 ≤ u) (h : a ≤ r / 2) :
    2 * a + (-u - r) ≤ 0 := by linarith

open Set
theorem decay {A P : ℝ → ℝ} (hA : ∀ x ≥ 0, HasDerivAt A (P x) x)
    (hp : ∀ x ≥ 0, 2 * A x + P x ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (2 * t) * A t ≤ A 0 := by
  let G := fun x => Real.exp (2 * x) * A x
  have d (x : ℝ) (hx : 0 ≤ x) : HasDerivAt G
      (Real.exp (2 * x) * (2 * A x + P x)) x := by
    convert ((((hasDerivAt_id' x).const_mul 2).exp).mul (hA x hx)) using 1
    ring
  have hm : AntitoneOn G (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun x hx => (d x hx).continuousAt.continuousWithinAt)
      (fun x hx => (d x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have hh : 0 ≤ x := interior_subset hx
    rw [(d x hh).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hp x hh)
  simpa [G] using hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht

theorem electric_magnetic {w : ℝ} (hw : 0 < w) (q p dw : ℝ) :
    -dw * (q / w) ^ 2 + dw * p ^ 2 = -(q ^ 2) * dw / w ^ 2 + p ^ 2 * dw := by
  field_simp

end RotationDomainLift
