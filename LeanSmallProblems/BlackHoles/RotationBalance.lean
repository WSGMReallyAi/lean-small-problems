module
public import LeanSmallProblems.BlackHoles.RotationModes

/-! # Balance of scalar sources

For independent electric charges the same quadratic form controls the
leading scalar response near Schwarzschild and the constant-scalar
Kerr–Newman embedding. The four-dimensional interpretation is in
notes/rotation-coupling.md.
-/
@[expose] public section
noncomputable section
namespace RotationBalance

variable {ι κ : Type*} [Fintype ι]

def source (a : ι → κ → ℝ) (Q : ι → ℝ) (k : κ) : ℝ :=
  ∑ i, a i k * Q i ^ 2
def Balanced (a : ι → κ → ℝ) (Q : ι → ℝ) := ∀ k, source a Q k = 0

/-- Scalar equation after substituting Fᵢ = Qᵢ F₁, where F₁² = I at the point. -/
theorem aligned (a : ι → κ → ℝ) (Q : ι → ℝ) {I : ℝ} (hi : I ≠ 0) :
    (∀ k, ∑ i, a i k * (Q i ^ 2 * I) = 0) ↔ Balanced a Q := by
  simp only [Balanced, source, ← mul_assoc, ← Finset.sum_mul, mul_eq_zero, hi, or_false]

/-- The scale needed to reproduce each component of the Maxwell stress. -/
theorem stress (Q : ι → ℝ) (C : ℝ) :
    (∑ i, Q i ^ 2 * C) = (Real.sqrt (∑ i, Q i ^ 2)) ^ 2 * C := by
  rw [Real.sq_sqrt (by positivity), Finset.sum_mul]

theorem all_charges (a : ι → κ → ℝ) :
    (∀ Q, Balanced a Q) ↔ ∀ i k, a i k = 0 := by
  classical
  constructor
  · intro H i k
    simpa [source] using H (fun j => if j = i then 1 else 0) k
  · intro H Q k
    simp [source, H]

/-- A local version: a balanced point and both neighboring points along one
charge axis force that entire coupling vector to vanish. -/
theorem axis {a : ι → κ → ℝ} {Q : ι → ℝ} (i : ι) [DecidableEq ι]
    {t : ℝ} (ht : t ≠ 0) (h : Balanced a Q)
    (hp : Balanced a (fun j => Q j + if j = i then t else 0))
    (hm : Balanced a (fun j => Q j - if j = i then t else 0)) :
    ∀ k, a i k = 0 := by
  intro k
  have e : source a (fun j => Q j + if j = i then t else 0) k +
      source a (fun j => Q j - if j = i then t else 0) k - 2 * source a Q k =
      2 * a i k * t ^ 2 := by
    unfold source
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hj
      simp [hj]; ring
    · simp
  rw [hp k, hm k, h k] at e
  exact (mul_eq_zero.mp (show a i k * t ^ 2 = 0 by linarith)).resolve_right (pow_ne_zero _ ht)

/-- In the original weighted scalar hyperplane the vector representing
evaluation at i is δᵢⱼ / pᵢ - 1. -/
def vec [DecidableEq ι] (p : ι → ℝ) (i j : ι) := (if j = i then (p i)⁻¹ else 0) - 1
def dot (p u v : ι → ℝ) := ∑ i, p i * u i * v i

section Weighted
variable [DecidableEq ι] {p : ι → ℝ} (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
include hp

theorem eval (i : ι) (v : ι → ℝ) :
    dot p (vec p i) v = v i - ∑ j, p j * v j := by
  simp [dot, vec, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, ite_mul, (hp i).ne']

include hs

theorem centered (i : ι) : ∑ j, p j * vec p i j = 0 := by
  simpa [dot, hs] using eval hp i (fun _ => 1)

theorem gram (i j : ι) :
    dot p (vec p i) (vec p j) = (if i = j then (p j)⁻¹ else 0) - 1 := by
  rw [eval hp, centered hp hs, sub_zero]
  rfl

/-- Original normalization Qᵢ = √pᵢ eᵢ. -/
theorem weighted (e : ι → ℝ) :
    Balanced (vec p) (fun i => Real.sqrt (p i) * e i) ↔ ∀ i j, e i ^ 2 = e j ^ 2 := by
  have h (j : ι) : source (vec p) (fun i => Real.sqrt (p i) * e i) j =
      e j ^ 2 - ∑ i, p i * e i ^ 2 := by
    simp [source, vec, mul_pow, Real.sq_sqrt (hp _).le, sub_mul,
      Finset.sum_sub_distrib, ite_mul, ← mul_assoc, (hp j).ne']
  unfold Balanced
  simp only [h, sub_eq_zero]
  constructor
  · intro H i j
    exact (H i).trans (H j).symm
  · intro H i
    rw [show (∑ j, p j * e j ^ 2) = ∑ j, p j * e i ^ 2 from
      Finset.sum_congr rfl (fun j _ => by rw [H j i]), ← Finset.sum_mul, hs, one_mul]

end Weighted

/-- The second order scalar coefficient for a ray of charges.
The radial equation is (r(r-h)u')' = 2B/r². -/
def response (h B r : ℝ) := -(2 * B / h) / r

theorem radial {h r : ℝ} (hh : 0 < h) (hr : h < r) (B : ℝ) :
    HasDerivAt (fun x => x * (x - h) * deriv (response h B) x) (2 * B / r ^ 2) r := by
  have h0 := hh.trans hr
  have d (x : ℝ) (hx : 0 < x) : deriv (response h B) x = 2 * B / h / x ^ 2 := by
    unfold response
    refine Eq.trans ((hasDerivAt_const x (-(2 * B / h))).div (hasDerivAt_id' x) hx.ne').deriv ?_
    ring
  have ht := ((hasDerivAt_id' r).mul ((hasDerivAt_id' r).sub_const h)).mul
    ((hasDerivAt_const r (2 * B / h)).div ((hasDerivAt_id' r).pow 2) (pow_ne_zero 2 h0.ne'))
  apply HasDerivAt.congr_of_eventuallyEq _ (show
    (fun x => x * (x - h) * deriv (response h B) x) =ᶠ[nhds r]
    (fun x => x * (x - h) * (2 * B / h / x ^ 2)) from by
      filter_upwards [lt_mem_nhds h0] with x hx using by rw [d x hx])
  convert ht using 1
  simp only [Pi.pow_apply, Pi.div_apply, Pi.mul_apply]
  field_simp
  ring

theorem response_zero {h r : ℝ} (hh : 0 < h) (hr : h < r)
    (a : ι → κ → ℝ) (Q : ι → ℝ) :
    (∀ k, response h (source a Q k) r = 0) ↔ Balanced a Q := by
  simp [Balanced, response, div_eq_zero_iff, hh.ne', (hh.trans hr).ne']

end RotationBalance
