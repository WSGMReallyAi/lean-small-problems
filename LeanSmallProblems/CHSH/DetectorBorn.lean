module
public import LeanSmallProblems.CHSH.DetectorRealization

/-! # Every finite projective tensor experiment defines a nonsignalling source -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Detector

open Matrix

namespace Experiment

variable {I O D : Type*} {X : I → Type*}
  [Fintype I] [DecidableEq I] [Fintype O] [Fintype D] [DecidableEq D]
  (E : Experiment X O D)

def joint (x : ∀ i, X i) (a : I → O) : Matrix (I → D) (I → D) ℝ :=
  tensorOp fun i => E.obs i (x i) (a i)

theorem joint_positive (x : ∀ i, X i) (a : I → O) :
    (E.joint x a).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (E.joint x a)
  have he : (E.joint x a).IsHermitian := tensorOp_herm _ fun i => E.herm i _ _
  rw [he.eq] at h
  simpa only [joint, tensorOp_mul, E.idem] using h

theorem born_eq (x : ∀ i, X i) (a : I → O) :
    E.born x a = star E.state ⬝ᵥ (E.joint x a *ᵥ E.state) := by
  simp only [born, joint, tensorOp, of_apply, dotProduct, mulVec, Pi.star_apply, star_trivial]
  simp_rw [mul_comm (E.state _) (∏ _ : I, _)]

theorem born_nonneg (x : ∀ i, X i) (a : I → O) : 0 ≤ E.born x a := by
  rw [born_eq]
  exact (E.joint_positive x a).dotProduct_mulVec_nonneg _

theorem born_sum (x : ∀ i, X i) : ∑ a, E.born x a = 1 := by
  have hc : ∑ a, E.joint x a = 1 :=
    tensorOp_sum (fun i => E.obs i (x i)) fun i => E.complete i _
  simp_rw [born_eq]
  rw [← dotProduct_sum, ← sum_mulVec, hc, one_mulVec]
  simpa [dotProduct] using E.unit

/-- The Born table, with positivity and total mass one derived from the matrices. -/
def source : Source X (fun _ => O) :=
  fun x => Prob.ofWeights _ (E.born_nonneg x) (E.born_sum x)

theorem realizes : Realizes E E.source := by
  classical
  intro x a
  simp [source, Prob.ofWeights, Prob.mass]

theorem product_test (x : ∀ i, X i) (f : I → O → ℝ) :
    (E.source x).E (fun a => ∏ i, f i (a i)) =
    ∑ u, E.state u * ∑ v, E.state v * ∏ i, ∑ b, E.obs i (x i) b (u i) (v i) * f i b := by
  change ∑ a : I → O, E.born x a * ∏ i, f i (a i) = _
  unfold born
  simp only [sum_mul, mul_assoc, mul_sum, ← prod_mul_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [Fintype.prod_sum (fun i b => E.obs i (x i) b (u i) (v i) * f i b)]
  simp only [mul_sum]

/-- When a set of settings stays fixed, the entire corresponding marginal stays fixed. -/
theorem ns [Nonempty O] : NS E.source := by
  classical
  intro x y f hf
  let r (i : I) (b : O) := if x i = y i then b else Classical.arbitrary O
  let R (a : I → O) := fun i => r i (a i)
  let g (z : I → O) (i : I) (b : O) : ℝ := if r i b = z i then 1 else 0
  have e (a : I → O) : f (R a) = f a := hf _ _ fun i h => by simp [R, r, h]
  have ef : f = fun a => ∑ z, f z * ∏ i, g z i (a i) := by
    funext a
    have h (z : I → O) : ∏ i, g z i (a i) = if R a = z then 1 else 0 := by
      simp [g, R, prod_boole, funext_iff]
    simp [h, e]
  have same (z : I → O) (i : I) (u v : D) :
      (∑ b, E.obs i (x i) b u v * g z i b) = ∑ b, E.obs i (y i) b u v * g z i b := by
    by_cases h : x i = y i
    · rw [h]
    · simp only [g, r, ite_eq_right h, ← sum_mul, ← Matrix.sum_apply, E.complete]
  rw [ef]
  simp_rw [Prob.linear_sum, Prob.scale, E.product_test, same]

end Experiment

end CHSH.Detector
