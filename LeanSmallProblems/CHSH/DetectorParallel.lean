module
public import Mathlib.Algebra.Order.Star.Real
public import LeanSmallProblems.CHSH.DetectorThreshold

/-! # Independent tensor products of multipartite real projective experiments -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Detector

open Matrix

variable {I K O D : Type*} {X : I → Type*}

/-- The basis of the global Hilbert space is the Cartesian product of the local
bases. One matrix per local input and answer. -/
structure Experiment (X : I → Type*) (O D : Type*) [Fintype I] [DecidableEq I]
    [Fintype O] [Fintype D] [DecidableEq D] where
  state : (I → D) → ℝ
  unit : ∑ u, state u * state u = 1
  obs : ∀ i, X i → O → Matrix D D ℝ
  herm : ∀ i x a, (obs i x a).IsHermitian
  idem : ∀ i x a, obs i x a * obs i x a = obs i x a
  complete : ∀ i x, ∑ a, obs i x a = 1

variable [Fintype I] [DecidableEq I] [Fintype O] [Fintype D] [DecidableEq D]

def Experiment.born (E : Experiment X O D) (x : ∀ i, X i) (a : I → O) : ℝ :=
  ∑ u, E.state u * ∑ v, E.state v * ∏ i, E.obs i (x i) (a i) (u i) (v i)

/-- One state on the finite tensor product and one family of local projective measurements
reproduce every entry of the probability table. -/
def Realizes (E : Experiment X O D) (P : Source X (fun _ => O)) :=
  ∀ x a, E.born x a = (P x).mass a

theorem Experiment.positive (E : Experiment X O D) (i) (x : X i) (a : O) :
    (E.obs i x a).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (E.obs i x a)
  rwa [(E.herm i x a).eq, E.idem] at h

section Tensor
variable [Fintype K] [DecidableEq K]

omit [DecidableEq D] in
/-- The canonical exchange of party and repetition indices in a sum of products. -/
theorem sum_product_swap (f : K → (I → D) → ℝ) :
    ∑ u : I → K → D, (∏ j, f j (fun i => u i j)) = ∏ j, ∑ v, f j v := by
  rw [Fintype.prod_sum f]
  exact (Equiv.piComm (fun (_ : I) (_ : K) => D)).sum_comp (fun u => ∏ j, f j (u j))

def tensorOp (M : K → Matrix D D ℝ) : Matrix (K → D) (K → D) ℝ :=
  Matrix.of fun u v => ∏ j, M j (u j) (v j)

omit [DecidableEq D] in
theorem tensorOp_mul (M N : K → Matrix D D ℝ) :
    tensorOp M * tensorOp N = tensorOp (fun j => M j * N j) := by
  ext u v
  simp only [Matrix.mul_apply, tensorOp, of_apply, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun j z => M j (u j) z * N j z (v j))).symm

omit [Fintype D] [DecidableEq D] [DecidableEq K] in
theorem tensorOp_herm (M : K → Matrix D D ℝ) (h : ∀ j, (M j).IsHermitian) :
    (tensorOp M).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [star_trivial, tensorOp, of_apply]
  refine prod_congr rfl fun k _ => ?_
  simpa using (h k).apply (i k) (j k)

omit [Fintype D] in
theorem tensorOp_sum (M : K → O → Matrix D D ℝ) (h : ∀ j, ∑ a, M j a = 1) :
    ∑ a : K → O, tensorOp (fun j => M j (a j)) = 1 := by
  ext u v
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [tensorOp, of_apply]
  rw [← Fintype.prod_sum (fun j a => M j a (u j) (v j))]
  have e (j : K) : ∑ a, M j a (u j) (v j) = if u j = v j then 1 else 0 := by
    rw [← Matrix.sum_apply, h, Matrix.one_apply]
  simp [e, prod_boole, funext_iff]

def parallel (E : K → Experiment X O D) : Experiment X (K → O) (K → D) where
  state u := ∏ j, (E j).state (fun i => u i j)
  unit := by
    simp only [← prod_mul_distrib]
    rw [sum_product_swap (fun j v => (E j).state v * (E j).state v)]
    simp [Experiment.unit]
  obs i x a := tensorOp (fun j => (E j).obs i x (a j))
  herm i x a := tensorOp_herm _ fun j => (E j).herm i x (a j)
  idem i x a := by simp only [tensorOp_mul, Experiment.idem]
  complete i x := tensorOp_sum (fun j => (E j).obs i x) (fun j => (E j).complete i x)

theorem parallel_born (E : K → Experiment X O D) (x : ∀ i, X i) (a : I → K → O) :
    (parallel E).born x a = ∏ j, (E j).born x (fun i => a i j) := by
  let g (j : K) (u v : I → D) :=
    (E j).state v * ∏ i, (E j).obs i (x i) (a i j) (u i) (v i)
  have e (u : I → K → D) :
      (∑ v, (parallel E).state v * ∏ i, (parallel E).obs i (x i) (a i) (u i) (v i)) =
      ∏ j, ∑ z, g j (fun i => u i j) z := by
    rw [← sum_product_swap (fun j z => g j (fun i => u i j) z)]
    refine sum_congr rfl fun v _ => ?_
    simp only [parallel, tensorOp, of_apply, g, prod_mul_distrib]
    congr 1
    rw [prod_comm]
  rw [Experiment.born]
  simp_rw [e]
  have hs (u : I → K → D) : (parallel E).state u = ∏ j, (E j).state (fun i => u i j) := rfl
  simp_rw [hs, ← prod_mul_distrib]
  exact sum_product_swap (fun j v => (E j).state v * ∑ z, g j v z)

end Tensor

end CHSH.Detector
