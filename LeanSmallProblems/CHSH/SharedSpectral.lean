module
public import LeanSmallProblems.CHSH.SharedCutoff
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Topology.UniformSpace.Dini

/-! # Continuous cutoff for tagged prediction scores

Use the square root of the excess above the threshold in place of a spectral
projection. This works in an arbitrary unital complex C*-algebra.
-/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace CHSH.Quantum.Shared.Spectral

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def excess (a : ℝ) (T : A) := cfc (fun t : ℝ => Real.sqrt (t - a)) T
def inverse (a : ℝ) (T : A) := cfc (fun t : ℝ => (max t a)⁻¹) T

variable {a C : ℝ} {T : A}

lemma inv_cont (ha : 0 < a) : Continuous (fun t : ℝ => (max t a)⁻¹) :=
  (continuous_id.max continuous_const).inv₀ fun _ => (lt_of_lt_of_le ha (le_max_right _ _)).ne'

omit [PartialOrder A] [StarOrderedRing A] in
lemma inv_bound (ha : 0 < a) (T : A) : ‖inverse a T‖ ≤ a⁻¹ := by
  refine norm_cfc_le (by positivity) fun t _ => ?_
  have ht := lt_of_lt_of_le ha (le_max_right t a)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (max t a)⁻¹)]
  exact one_div_le_one_div_of_le ha (le_max_right _ _) |>.trans_eq (one_div _)
    |>.trans' (le_of_eq (one_div _).symm)

omit [PartialOrder A] [StarOrderedRing A] in
lemma excess_bound (ha : 0 < a) (hC : ‖T‖ ≤ C) : ‖excess a T‖ ≤ Real.sqrt C := by
  refine norm_cfc_le (Real.sqrt_nonneg _) fun t ht => ?_
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt ((sub_le_self _ ha.le).trans
    ((le_abs_self t).trans ((spectrum.norm_le_norm_of_mem ht).trans hC)))

theorem score (a : ℝ) (hT : IsSelfAdjoint T) :
    T ≤ algebraMap ℝ A a + star (excess a T) * excess a T := by
  have h : cfc (id : ℝ → ℝ) T ≤ cfc (fun t : ℝ =>
      a + Real.sqrt (t - a) * Real.sqrt (t - a)) T := by
    refine (cfc_le_iff _ _ T).mpr fun t _ => ?_
    rw [← sq, Real.sq_sqrt']
    exact sub_le_iff_le_add'.mp (le_max_left _ _)
  rw [cfc_id ℝ T, cfc_add T (fun _ : ℝ => a) (fun t => Real.sqrt (t-a) * Real.sqrt (t-a)),
    cfc_const a T, cfc_mul (fun t : ℝ => Real.sqrt (t-a)) (fun t => Real.sqrt (t-a)) T] at h
  simpa only [excess, ← cfc_star, star_trivial] using h

omit [PartialOrder A] [StarOrderedRing A] in
theorem stop (ha : 0 < a) (hT : IsSelfAdjoint T) :
    excess a T * inverse a T * T = excess a T := by
  let f (t : ℝ) := Real.sqrt (t - a)
  let g (t : ℝ) := (max t a)⁻¹
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := inv_cont ha
  change cfc f T * cfc g T * T = cfc f T
  rw [← cfc_mul f g T hf.continuousOn hg.continuousOn]
  conv_lhs => rhs; rw [← cfc_id ℝ T]
  rw [← cfc_mul (fun t => f t * g t) id T (hf.mul hg).continuousOn]
  refine cfc_congr fun t _ => ?_
  change Real.sqrt (t - a) * (max t a)⁻¹ * t = Real.sqrt (t - a)
  rcases le_total t a with ht|ht
  · rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr ht), zero_mul, zero_mul]
  · rw [max_eq_left ht, mul_assoc, inv_mul_cancel₀ (ha.trans_le ht).ne', mul_one]

omit [PartialOrder A] [StarOrderedRing A] in
theorem compatible {G : A} (h : Commute T G) (a : ℝ) :
    Commute (excess a T) G ∧ Commute (inverse a T) G :=
  ⟨h.cfc_real _, h.cfc_real _⟩

theorem score_sum {Z : Type*} [Fintype Z] (T G : Z → A)
    (hT : ∀ z, IsSelfAdjoint (T z)) (hg : ∑ z, star (G z) * G z = 1) (a : ℝ) :
    ∑ z, star (G z) * T z * G z ≤ algebraMap ℝ A a +
      ∑ z, star (excess a (T z) * G z) * (excess a (T z) * G z) := by
  calc
    _ ≤ ∑ z, ((algebraMap ℝ A a) * (star (G z) * G z) +
        star (excess a (T z) * G z) * (excess a (T z) * G z)) := by
      refine sum_le_sum fun z _ => ?_
      have h := star_left_conjugate_le_conjugate (score a (hT z)) (G z)
      rw [mul_add, add_mul, ← Algebra.commutes, mul_assoc] at h
      simpa only [star_mul, mul_assoc] using h
    _ = _ := by rw [sum_add_distrib, ← mul_sum, hg, mul_one]

/-- Common depth for all points of a compact parameter space. -/
theorem depth {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (g : ℕ → X → ℝ) (v : X → ℝ) (cg : ∀ k, Continuous (g k))
    (mono : Monotone g) (cv : Continuous v)
    (lim : ∀ x, Tendsto (fun k => g k x) atTop (𝓝 (v x))) {ε : ℝ} (he : 0 < ε) :
    ∃ K, ∀ k ≥ K, ∀ x, |v x - g k x| < ε := by
  have h := Monotone.tendstoUniformly_of_forall_tendsto cg mono cv lim
  simpa only [Real.dist_eq, eventually_atTop] using Metric.tendstoUniformly_iff.mp h ε he

end CHSH.Quantum.Shared.Spectral
