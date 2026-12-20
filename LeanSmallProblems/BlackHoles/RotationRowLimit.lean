module
public import LeanSmallProblems.BlackHoles.RotationDecision
public import Mathlib.Topology.MetricSpace.Contracting

/-! # A fixed point estimate independent of the numbers of sources and outputs -/
@[expose] public section
noncomputable section
namespace RotationRowLimit
open scoped NNReal

variable {I J E : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def mix (K : I → J → ℝ) (f : J → E) : I → E := fun i => ∑ j, K i j • f j

def Rows (K : I → J → ℝ) (d : ℝ) : Prop := ∀ i, ∑ j, |K i j| ≤ d

theorem estimate {K : I → J → ℝ} {d B : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ B)
    (hk : Rows K d) {f : J → E} (hf : ∀ j, ‖f j‖ ≤ B) : ‖mix K f‖ ≤ d * B := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hd hb)).mpr
  intro i
  unfold mix
  calc
    _ ≤ ∑ j, ‖K i j • f j‖ := norm_sum_le _ _
    _ ≤ ∑ j, |K i j| * B := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hf j) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hk i) hb

omit [Fintype I] in
theorem diff (K : I → J → ℝ) (f g : J → E) :
    mix K f - mix K g = mix K (fun j => f j - g j) := by
  ext i
  simp [mix, smul_sub, Finset.sum_sub_distrib]

theorem response {K : I → J → ℝ} {d L : ℝ} (hd : 0 ≤ d) (hl : 0 ≤ L)
    (hk : Rows K d) {x y : I → E} {f g : J → E}
    (h : ∀ j, ‖f j - g j‖ ≤ L * ‖x - y‖) :
    ‖mix K f - mix K g‖ ≤ d * L * ‖x - y‖ := by
  rw [diff, mul_assoc]
  exact estimate hd (by positivity) hk h

/-- A single response map works for any finite label sets. -/
theorem solve [CompleteSpace E] {K : I → J → ℝ} {d L B R : ℝ}
    (hd : 0 ≤ d) (hl : 0 ≤ L) (hb : 0 ≤ B) (hr : 0 ≤ R)
    (hk : Rows K d) (hin : d * B ≤ R) (hc : d * L < 1)
    (f : (I → E) → J → E)
    (hB : ∀ x, ‖x‖ ≤ R → ∀ j, ‖f x j‖ ≤ B)
    (hL : ∀ x, ‖x‖ ≤ R → ∀ y, ‖y‖ ≤ R → ∀ j, ‖f x j - f y j‖ ≤ L * ‖x - y‖) :
    ∃! x, ‖x‖ ≤ R ∧ mix K (f x) = x := by
  let S := Metric.closedBall (0 : I → E) R
  have mem : ∀ x, x ∈ S ↔ ‖x‖ ≤ R := by simp [S, Metric.mem_closedBall]
  let _ : IsClosed S := Metric.isClosed_closedBall
  let _ : Nonempty S := ⟨⟨0, (mem 0).mpr (by simpa using hr)⟩⟩
  let T : S → S := fun x =>
    ⟨mix K (f x), (mem _).mpr ((estimate hd hb hk (hB x ((mem _).mp x.property))).trans hin)⟩
  have hT : ContractingWith (⟨d * L, mul_nonneg hd hl⟩ : ℝ≥0) T := by
    refine ⟨hc, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact response hd hl hk (hL x ((mem _).mp x.property) y ((mem _).mp y.property))
  let z := hT.fixedPoint T
  refine ⟨z.val, ⟨(mem _).mp z.property, congrArg Subtype.val hT.fixedPoint_isFixedPt⟩, ?_⟩
  rintro x ⟨hx, he⟩
  let y : S := ⟨x, (mem _).mpr hx⟩
  have hy : Function.IsFixedPt T y := Subtype.ext he
  exact congrArg Subtype.val (hT.fixedPoint_unique hy)

theorem residual {K : I → J → ℝ} {d L : ℝ} (hd : 0 ≤ d) (hl : 0 ≤ L)
    (hk : Rows K d) (hc : d * L < 1) {x y : I → E} {f g : J → E}
    (h : ∀ j, ‖f j - g j‖ ≤ L * ‖x - y‖) (hx : mix K f = x) :
    ‖x - y‖ ≤ ‖mix K g - y‖ / (1 - d * L) := by
  have e := response hd hl hk h
  rw [hx] at e
  rw [le_div_iff₀ (by linarith)]
  have ht := dist_triangle x (mix K g) y
  simp only [dist_eq_norm] at ht
  nlinarith

end RotationRowLimit
