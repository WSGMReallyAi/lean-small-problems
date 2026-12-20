module
public import LeanSmallProblems.BlackHoles.RotationConvergence
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Nonlinear residual of the axial slow-rotation equations

All rows are divided by W. The input includes the spin; the first output is the spin.
Z is the space of rescaled profiles with that parameter, A is the Banach algebra
of even functions. Jets are bounded linear evaluations, including at the axes.
See notes/rotation-convergence.md for the realization and proof of the linear hypotheses.
-/
@[expose] public section
noncomputable section
namespace RotationResidual
open NormedSpace RotationConvergence
variable {Z A ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [Fintype ι]

/-- For f = W u, the four entries are u, ∂s f / (τ W), ∂y u and
the corresponding linear principal part on f divided by W. -/
structure Jet (Z A : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedCommRing A] [NormedAlgebra ℝ A] where
  val : Z →L[ℝ] A
  rad : Z →L[ℝ] A
  ang : Z →L[ℝ] A
  lap : Z →L[ℝ] A

structure Model (Z A ι : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedCommRing A] [NormedAlgebra ℝ A] where
  spin : Z →L[ℝ] ℝ
  v : ι → Jet Z A
  c : ι → Jet Z A
  b : ι → Jet Z A
  d : Jet Z A
  p : ι → A
  e : ι → A
  W : A
  S : A
  y : A
  tau2 : A
  a : ι → A
  m : ι → A
  g : A
  ga : ι → A
  gm : ι → A
  la : ι → A
  lm : ι → A
  lg : A

variable (D : Model Z A ι)

def meanV (z : Z) := ∑ i, D.p i * (D.v i).val z
def meanRad (z : Z) := ∑ i, D.p i * (D.v i).rad z
def meanAng (z : Z) := ∑ i, D.p i * (D.v i).ang z
def electric (i : ι) (z : Z) :=
  D.e i + D.W * (D.S * (D.c i).ang z - 2 * D.y * (D.c i).val z)
def magnetic (i : ι) (z : Z) :=
  D.W * (D.S * (D.b i).ang z - 2 * D.y * (D.b i).val z)
def radialTwist (z : Z) :=
  D.d.rad z - 4 * D.W * ∑ i, D.p i * (D.b i).val z * (D.c i).rad z
def polarTwist (z : Z) :=
  6 * (D.spin z • (1 : A)) + D.W * (D.S * D.d.ang z - 4 * D.y * D.d.val z -
    4 * ∑ i, D.p i * (D.b i).val z * electric D i z)

@[local fun_prop] private theorem analytic_exp {f : Z → A} {z : Z}
    (hf : AnalyticAt ℝ f z) : AnalyticAt ℝ (fun x => exp (f x)) z :=
  (exp_analytic (𝕂 := ℝ) _).comp hf

attribute [local fun_prop] ContinuousLinearMap.analyticAt

def magEnergy (i : ι) (z : Z) :=
  D.m i * exp (D.W * ((D.v i).val z - 2 * meanV D z)) *
    (D.S * D.W ^ 2 * D.tau2 * (D.b i).rad z ^ 2 + magnetic D i z ^ 2)

def vRow (i : ι) (z : Z) :=
  (D.v i).lap z + 2 * D.a i *
    (exp (-(D.W * (D.v i).val z)) *
      (D.S * D.W ^ 2 * D.tau2 * (D.c i).rad z ^ 2 + electric D i z ^ 2) - D.e i ^ 2) -
    2 * magEnergy D i z + 4 * (∑ j, D.p j * magEnergy D j z) +
    D.g * exp (-(2 * D.W * meanV D z)) *
      (D.S ^ 2 * D.W ^ 2 * D.tau2 * radialTwist D z ^ 2 + D.S * polarTwist D z ^ 2)

def cRow (i : ι) (z : Z) :=
  (D.c i).lap z + D.la i * (D.c i).rad z -
    D.W * D.tau2 * (D.v i).rad z * (D.c i).rad z - (D.v i).ang z * electric D i z -
    D.ga i * exp (D.W * ((D.v i).val z - 2 * meanV D z)) *
      (D.S * D.W ^ 2 * D.tau2 * (D.b i).rad z * radialTwist D z +
        magnetic D i z * polarTwist D z)

def bRow (i : ι) (z : Z) :=
  (D.b i).lap z + D.lm i * (D.b i).rad z +
    D.W * D.tau2 * ((D.v i).rad z - 2 * meanRad D z) * (D.b i).rad z +
    ((D.v i).ang z - 2 * meanAng D z) * magnetic D i z +
    D.gm i * exp (-(D.W * (D.v i).val z)) *
      (D.S * D.W ^ 2 * D.tau2 * (D.c i).rad z * radialTwist D z +
        electric D i z * polarTwist D z)

def dRow (z : Z) :=
  D.d.lap z + D.lg * radialTwist D z -
    2 * D.W * D.tau2 * meanRad D z * radialTwist D z - 2 * meanAng D z * polarTwist D z -
    4 * ∑ i, D.p i * (D.W * (D.b i).val z * (D.c i).lap z +
      D.W * D.tau2 * (D.b i).rad z * (D.c i).rad z + (D.b i).ang z * electric D i z)

abbrev Target (A ι : Type*) := ℝ × (ι → A) × (ι → A) × (ι → A) × A

def residual (z : Z) : Target A ι :=
  (D.spin z, fun i => vRow D i z, fun i => cRow D i z, fun i => bRow D i z, dRow D z)

omit [CompleteSpace A] in
@[local fun_prop] private theorem analytic_mean (z : Z) : AnalyticAt ℝ (meanV D) z := by
  unfold meanV
  fun_prop

omit [CompleteSpace A] [Fintype ι] in
@[local fun_prop] private theorem analytic_electric (i : ι) (z : Z) :
    AnalyticAt ℝ (electric D i) z := by unfold electric; fun_prop

omit [CompleteSpace A] [Fintype ι] in
@[local fun_prop] private theorem analytic_magnetic (i : ι) (z : Z) :
    AnalyticAt ℝ (magnetic D i) z := by unfold magnetic; fun_prop

omit [CompleteSpace A] in
@[local fun_prop] private theorem analytic_radialTwist (z : Z) :
    AnalyticAt ℝ (radialTwist D) z := by unfold radialTwist; fun_prop

omit [CompleteSpace A] in
@[local fun_prop] private theorem analytic_polarTwist (z : Z) :
    AnalyticAt ℝ (polarTwist D) z := by unfold polarTwist; fun_prop

@[local fun_prop] private theorem analytic_magEnergy (i : ι) (z : Z) :
    AnalyticAt ℝ (magEnergy D i) z := by unfold magEnergy; fun_prop

theorem analytic (z : Z) : AnalyticAt ℝ (residual D) z := by
  unfold residual
  refine (D.spin.analyticAt z).prod ((AnalyticAt.pi ?_).prod
    ((AnalyticAt.pi ?_).prod ((AnalyticAt.pi ?_).prod ?_)))
  · intro i; unfold vRow; fun_prop
  · intro i; unfold cRow; fun_prop
  · intro i; unfold bRow meanRad meanAng; fun_prop
  · unfold dRow meanRad meanAng; fun_prop

omit [CompleteSpace A] in
theorem static : residual D 0 = 0 := by
  simp [residual, vRow, cRow, bRow, dRow, meanV, meanRad, meanAng, magEnergy,
    electric, magnetic, polarTwist, radialTwist, exp_zero]
  rfl

@[local fun_prop] private theorem ex_diff {f : Z → A} {z : Z}
    (hf : DifferentiableAt ℝ f z) : DifferentiableAt ℝ (fun x => exp (f x)) z :=
  ((exp_analytic (𝕂 := ℝ) _).differentiableAt).comp z hf

private theorem dexp {f : Z → A} (hf : DifferentiableAt ℝ f 0) (h : f 0 = 0) :
    fderiv ℝ (fun x => exp (f x)) 0 = fderiv ℝ f 0 := by
  have he : HasFDerivAt exp (1 : A →L[ℝ] A) (f 0) := h.symm ▸ hasFDerivAt_exp_zero
  exact (he.comp 0 hf.hasFDerivAt).fderiv.trans (by ext; simp)

omit [CompleteSpace A] [Fintype ι] in
private theorem electric_diff (i : ι) (z : Z) :
    fderiv ℝ (electric D i) 0 z =
    D.W * (D.S * (D.c i).ang z - 2 * D.y * (D.c i).val z) := by
  unfold electric
  simp (disch := fun_prop) [fderiv_fun_mul, fderiv_fun_sub,
    fderiv_fun_const, smul_eq_mul]

omit [CompleteSpace A] in
private theorem radial_diff (z : Z) :
    fderiv ℝ (radialTwist D) 0 z = D.d.rad z := by
  unfold radialTwist
  simp (disch := fun_prop) [fderiv_fun_mul, fderiv_fun_sub, fderiv_fun_sum, fderiv_fun_const]

omit [CompleteSpace A] in
private theorem polar_diff (z : Z) :
    fderiv ℝ (polarTwist D) 0 z =
      6 * (D.spin z • (1 : A)) + D.W * (D.S * D.d.ang z - 4 * D.y * D.d.val z -
        4 * ∑ i, D.p i * D.e i * (D.b i).val z) := by
  unfold polarTwist electric
  simp (disch := fun_prop) [fderiv_fun_mul, fderiv_fun_sub, fderiv_fun_sum, fderiv_fun_add,
    fderiv_fun_const, fderiv_fun_smul, smul_eq_mul]
  simp only [mul_comm, mul_left_comm, mul_assoc]

private theorem energy_diff (i : ι) (z : Z) :
    fderiv ℝ (magEnergy D i) 0 z = 0 := by
  unfold magEnergy magnetic meanV
  simp (disch := fun_prop) [pow_two, fderiv_fun_mul, fderiv_fun_add, fderiv_fun_const]

def vLin (i : ι) (z : Z) :=
  (D.v i).lap z + 2 * D.a i *
    (2 * D.e i * (D.W * (D.S * (D.c i).ang z - 2 * D.y * (D.c i).val z)) -
      D.W * (D.v i).val z * D.e i ^ 2)

def cLin (i : ι) (z : Z) :=
  (D.c i).lap z + D.la i * (D.c i).rad z - (D.v i).ang z * D.e i

def bLin (i : ι) (z : Z) :=
  (D.b i).lap z + D.lm i * (D.b i).rad z +
    D.gm i * D.e i * (6 * (D.spin z • (1 : A)) + D.W *
      (D.S * D.d.ang z - 4 * D.y * D.d.val z - 4 * ∑ j, D.p j * D.e j * (D.b j).val z))

def dLin (z : Z) := D.d.lap z + D.lg * D.d.rad z -
    4 * ∑ i, D.p i * (D.b i).ang z * D.e i

theorem v_diff (i : ι) (z : Z) : fderiv ℝ (vRow D i) 0 z = vLin D i z := by
  unfold vRow vLin
  simp (disch := first | fun_prop | simp [meanV]) [pow_two, fderiv_fun_mul, fderiv_fun_add,
    fderiv_fun_sub, fderiv_fun_const, fderiv_fun_neg, fderiv_fun_sum, dexp,
    smul_eq_mul, energy_diff, electric_diff, show electric D i 0 = D.e i by simp [electric],
    show radialTwist D 0 = 0 by simp [radialTwist],
    show polarTwist D 0 = 0 by simp [polarTwist]]
  ring

theorem c_diff (i : ι) (z : Z) : fderiv ℝ (cRow D i) 0 z = cLin D i z := by
  unfold cRow cLin
  simp (disch := fun_prop) [fderiv_fun_mul, fderiv_fun_add, fderiv_fun_sub, fderiv_fun_const,
    smul_eq_mul, show electric D i 0 = D.e i by simp [electric],
    show magnetic D i 0 = 0 by simp [magnetic],
    show radialTwist D 0 = 0 by simp [radialTwist],
    show polarTwist D 0 = 0 by simp [polarTwist]]
  ring

theorem b_diff (i : ι) (z : Z) : fderiv ℝ (bRow D i) 0 z = bLin D i z := by
  unfold bRow bLin meanRad meanAng
  simp (disch := fun_prop) [fderiv_fun_mul, fderiv_fun_add, fderiv_fun_sub,
    fderiv_fun_const, smul_eq_mul, polar_diff, show electric D i 0 = D.e i by simp [electric],
    show magnetic D i 0 = 0 by simp [magnetic], exp_zero,
    show radialTwist D 0 = 0 by simp [radialTwist],
    show polarTwist D 0 = 0 by simp [polarTwist]]
  ring

omit [CompleteSpace A] in
theorem d_diff (z : Z) : fderiv ℝ (dRow D) 0 z = dLin D z := by
  unfold dRow dLin meanRad meanAng
  simp (disch := fun_prop) [fderiv_fun_mul, fderiv_fun_add, fderiv_fun_sub,
    fderiv_fun_const, fderiv_fun_sum, smul_eq_mul, radial_diff,
    show ∀ j, electric D j 0 = D.e j by simp [electric],
    show radialTwist D 0 = 0 by simp [radialTwist],
    show polarTwist D 0 = 0 by simp [polarTwist]]
  simp only [mul_comm, mul_left_comm]

def linear (z : Z) : Target A ι :=
  (D.spin z, fun i => vLin D i z, fun i => cLin D i z, fun i => bLin D i z, dLin D z)

theorem linearization (z : Z) : fderiv ℝ (residual D) 0 z = linear D z := by
  unfold residual linear
  have hd : DifferentiableAt ℝ (residual D) 0 := (analytic D _).differentiableAt
  have h₁ : DifferentiableAt ℝ (fun z i => vRow D i z) 0 := hd.snd.fst
  have h₂ : DifferentiableAt ℝ (fun z i => cRow D i z) 0 := hd.snd.snd.fst
  have h₃ : DifferentiableAt ℝ (fun z i => bRow D i z) 0 := hd.snd.snd.snd.fst
  have h₄ : DifferentiableAt ℝ (dRow D) 0 := hd.snd.snd.snd.snd
  rw [(D.spin.differentiableAt).fderiv_prodMk (h₁.prodMk (h₂.prodMk (h₃.prodMk h₄))),
    h₁.fderiv_prodMk (h₂.prodMk (h₃.prodMk h₄)), h₂.fderiv_prodMk (h₃.prodMk h₄),
    h₃.fderiv_prodMk h₄, fderiv_pi (differentiableAt_pi.mp h₁),
    fderiv_pi (differentiableAt_pi.mp h₂), fderiv_pi (differentiableAt_pi.mp h₃)]
  simp [v_diff, c_diff, b_diff, d_diff]

/-- Target for unit spin and vanishing field equations. -/
def unitSpin (A ι : Type*) [NormedCommRing A] : Target A ι := (1, 0, 0, 0, 0)

theorem convergence [CompleteSpace Z] (T : Z ≃L[ℝ] Target A ι)
    (hc : IsCompactOperator (fun z => T z - linear D z))
    (hz : ∀ z, linear D z = 0 → z = 0) :
    Converges (residual D) (unitSpin A ι) := by
  have h : (fun z => T z - linear D z) =
      ⇑(T.toContinuousLinearMap - fderiv ℝ (residual D) 0) := by
    funext z
    rw [sub_apply, linearization]
    rfl
  rw [h] at hc
  exact converge _ (analytic D _) (static D) T hc (fun z h' => hz z
    ((linearization D z).symm.trans h'))

end RotationResidual
