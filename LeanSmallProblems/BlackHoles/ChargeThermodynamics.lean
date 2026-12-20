module
public import LeanSmallProblems.BlackHoles.ManyChargeHeat
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Fixed charges and angular momentum along the nonextremality parameter

Choose units where the reference m is 1. During differentiation u varies near 1,
the charge squares 4 Xᵢ(Xᵢ-1) and angular momentum J remain fixed.
The entropy variable x = S/π and temperature variable theta = 4π T are dimensionless
in these units. The calculation uses the outer branch with positive temperature.
-/

@[expose] public section
noncomputable section
namespace ManyChargeHeat
open Finset RotatingHeat

variable {ι : Type*} [Fintype ι]

/-- Uniform weights and arbitrary dimensionless independent charges. -/
def charges [Nonempty ι] (Q : ι → ℝ) : Data ι where
  p _ := (Fintype.card ι : ℝ)⁻¹
  X i := (√(1 + Q i ^ 2) + 1) / 2
  hp _ := by positivity
  total := by
    have h : 0 < (Fintype.card ι : ℝ) := by positivity
    simp [h.ne']
  one i := by
    have h := Real.sq_sqrt (show 0 ≤ 1 + Q i ^ 2 by positivity)
    nlinarith [Real.sqrt_nonneg (1 + Q i ^ 2), sq_nonneg (Q i)]

theorem charge_sq [Nonempty ι] (Q : ι → ℝ) (i : ι) :
    4 * (charges Q).X i * ((charges Q).X i - 1) = Q i ^ 2 := by
  dsimp [charges]
  nlinarith [Real.sq_sqrt (show 0 ≤ 1 + Q i ^ 2 by positivity)]

namespace Data
variable (D : Data ι)

def energy (i : ι) (u : ℝ) := √(u ^ 2 + 4 * D.X i * (D.X i - 1))
def mass (u : ℝ) := ∑ i, D.p i * D.energy i u
def factor (i : ι) (u : ℝ) := (D.energy i u + u) / 2
def plus (u : ℝ) := ∏ i, D.factor i u ^ D.p i
def minus (u : ℝ) := D.A * D.B / D.plus u
def L (u : ℝ) := D.plus u ^ 2 + D.minus u ^ 2
def H (u : ℝ) := D.plus u ^ 2 - D.minus u ^ 2
def root (J u : ℝ) := √(D.H u ^ 2 - J ^ 2)
def entropy (J u : ℝ) := 2 * (D.L u + D.root J u)
def theta (J u : ℝ) := 2 * u * (D.root J u / D.H u) / D.entropy J u

theorem energy_one (i : ι) : D.energy i 1 = 2 * D.X i - 1 := by
  unfold energy
  rw [show 1 ^ 2 + 4 * D.X i * (D.X i - 1) = (2 * D.X i - 1) ^ 2 by ring,
    Real.sqrt_sq (by linarith [D.one i])]

theorem energy_deriv (i : ι) : HasDerivAt (D.energy i) (2 * D.X i - 1)⁻¹ 1 := by
  have h := ((hasDerivAt_id' (1 : ℝ)).pow 2).add_const (4 * D.X i * (D.X i - 1))
  have hr : 0 < 1 ^ 2 + 4 * D.X i * (D.X i - 1) := by
    have := D.pos i
    have := sub_nonneg.mpr (D.one i)
    positivity
  convert (h.sqrt hr.ne') using 1
  · rfl
  change _ = ((2 : ℕ) : ℝ) * (1 : ℝ) ^ (2 - 1 : ℕ) * 1 / (2 * D.energy i 1)
  rw [D.energy_one]
  have : 0 < 2 * D.X i - 1 := by linarith [D.one i]
  norm_num
  field_simp

theorem mass_deriv : HasDerivAt D.mass D.g 1 :=
  HasDerivAt.fun_sum (A := fun i u => D.p i * D.energy i u)
    (A' := fun i => D.p i * (2 * D.X i - 1)⁻¹)
    fun i _ => (D.energy_deriv i).const_mul _

theorem factor_one (i : ι) : D.factor i 1 = D.X i := by
  unfold factor
  rw [D.energy_one]
  ring

theorem plus_one : D.plus 1 = D.A := by simp [plus, A, factor_one]

theorem minus_one : D.minus 1 = D.B := by
  unfold minus
  rw [plus_one, mul_div_cancel_left₀ _ D.Apos.ne']

theorem plus_deriv : HasDerivAt D.plus (D.g * D.A) 1 := by
  classical
  have h (i : ι) : HasDerivAt (fun u => D.factor i u ^ D.p i)
      (D.p i * (2 * D.X i - 1)⁻¹ * D.X i ^ D.p i) 1 := by
    have hf : HasDerivAt (D.factor i) ((2 * D.X i - 1)⁻¹ * D.X i) 1 := by
      convert ((D.energy_deriv i).add (hasDerivAt_id' (1 : ℝ))).div_const 2 using 1
      · rfl
      have : 0 < 2 * D.X i - 1 := by linarith [D.one i]
      field_simp
      ring
    have hx := D.pos i
    convert hf.rpow_const (p := D.p i) (.inl (by rw [D.factor_one]; exact hx.ne')) using 1
    rw [D.factor_one, Real.rpow_sub_one hx.ne']
    field_simp
  have H := HasDerivAt.finsetProd (u := univ) (fun i _ => h i)
  convert H using 1
  · funext u
    simp [plus]
  unfold g
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  simp only [D.factor_one, smul_eq_mul]
  unfold A
  rw [← prod_erase_mul _ _ hi]
  ring

theorem minus_deriv : HasDerivAt D.minus (-(D.g * D.B)) 1 := by
  have h := D.Apos
  convert (hasDerivAt_const (1 : ℝ) (D.A * D.B)).fun_div D.plus_deriv
    (by rw [D.plus_one]; exact h.ne') using 1
  · rfl
  rw [D.plus_one]
  field_simp
  ring

theorem H_one : D.H 1 = D.A ^ 2 - D.B ^ 2 := by simp [H, plus_one, minus_one]
theorem L_one : D.L 1 = D.A ^ 2 + D.B ^ 2 := by simp [L, plus_one, minus_one]
theorem H_pos : 0 < D.H 1 := D.H_one.symm ▸ D.gap

theorem H_deriv : HasDerivAt D.H (2 * D.g * D.L 1) 1 := by
  convert (D.plus_deriv.pow 2).sub (D.minus_deriv.pow 2) using 1
  · rfl
  simp [plus_one, minus_one, L_one]
  ring

theorem L_deriv : HasDerivAt D.L (2 * D.g * D.H 1) 1 := by
  convert (D.plus_deriv.pow 2).add (D.minus_deriv.pow 2) using 1
  · rfl
  simp [plus_one, minus_one, H_one]
  ring

variable {J c : ℝ}

theorem root_one (hc : 0 ≤ c) (hj : J ^ 2 = (1 - c ^ 2) * D.H 1 ^ 2) :
    D.root J 1 = c * D.H 1 := by
  unfold root
  rw [hj, show D.H 1 ^ 2 - (1 - c ^ 2) * D.H 1 ^ 2 = (c * D.H 1) ^ 2 by ring,
    Real.sqrt_sq (mul_nonneg hc D.H_pos.le)]

theorem entropy_one (hc : 0 ≤ c) (hj : J ^ 2 = (1 - c ^ 2) * D.H 1 ^ 2) :
    D.entropy J 1 = D.F c := by
  unfold entropy F
  rw [D.root_one hc hj, H_one, L_one]
  ring

theorem root_deriv (hc : 0 < c) (hj : J ^ 2 = (1 - c ^ 2) * D.H 1 ^ 2) :
    HasDerivAt (D.root J) (2 * D.g * D.L 1 / c) 1 := by
  have hh := D.H_pos
  have he := D.root_one hc.le hj
  have ht : 0 < D.H 1 ^ 2 - J ^ 2 :=
    Real.sqrt_pos.mp (show 0 < D.root J 1 by rw [he]; exact mul_pos hc hh)
  convert ((D.H_deriv.pow 2).sub_const (J ^ 2)).sqrt ht.ne' using 1
  · rfl
  change _ = ((2 : ℕ) : ℝ) * D.H 1 ^ (2 - 1 : ℕ) * (2 * D.g * D.L 1) / (2 * D.root J 1)
  rw [he]
  norm_num
  field_simp

theorem entropy_deriv (hc : 0 < c) (hj : J ^ 2 = (1 - c ^ 2) * D.H 1 ^ 2) :
    HasDerivAt (D.entropy J) (2 * D.g * D.F c / c) 1 := by
  convert (D.L_deriv.add (D.root_deriv hc hj)).const_mul 2 using 1
  · rfl
  rw [← D.entropy_one hc.le hj]
  unfold entropy
  rw [D.root_one hc.le hj]
  field_simp
  ring

theorem theta_one (hc : 0 ≤ c) (hj : J ^ 2 = (1 - c ^ 2) * D.H 1 ^ 2) :
    D.theta J 1 = 2 * c / D.F c := by
  unfold theta
  rw [D.root_one hc hj, D.entropy_one hc hj, mul_div_cancel_right₀ _ D.H_pos.ne', mul_one]

theorem theta_deriv (hc : 0 < c) (hc' : c ≤ 1) (hj : J ^ 2 = (1 - c ^ 2) * D.H 1 ^ 2) :
    HasDerivAt (D.theta J)
      (2 * (c + 2 * D.g * (1 - c ^ 2) * (D.L 1 / D.H 1) / c - 2 * D.g) / D.F c) 1 := by
  have hh := D.H_pos
  have hf := D.Fpos hc.le hc'
  have h := (D.root_deriv hc hj).fun_div D.H_deriv hh.ne'
  convert (((hasDerivAt_id' (1 : ℝ)).const_mul 2).fun_mul h).fun_div
    (D.entropy_deriv hc hj) (by rw [D.entropy_one hc.le hj]; exact hf.ne') using 1
  · rfl
  rw [D.root_one hc.le hj, D.entropy_one hc.le hj]
  field_simp


/-- 4π√x T and 4π² x^(3/2) (U + 3T/(2S)) via the fixed-J parametric derivative. -/
def Z (J : ℝ) := √(D.entropy J 1) * D.theta J 1
def Y (J : ℝ) := D.entropy J 1 * √(D.entropy J 1) *
    (deriv (D.theta J) 1 / deriv (D.entropy J) 1) + 3 * D.Z J / 2

theorem reduction (hc : 0 < c) (hc' : c ≤ 1) (hj : J ^ 2 = (1 - c ^ 2) * D.H 1 ^ 2) :
    0 < deriv (D.entropy J) 1 ∧
    D.theta J 1 = 4 * deriv D.mass 1 / deriv (D.entropy J) 1 ∧
    D.Z J = D.zeta c ∧ D.Y J = D.response c ∧
    4 * J ^ 2 / D.entropy J 1 ^ 2 = D.spinSq c := by
  have hg := D.g_bounds.1
  have hf := D.Fpos hc.le hc'
  have hs := Real.sqrt_pos.mpr hf
  have hh := D.H_pos
  have he : D.Z J = D.zeta c := by
    unfold Z zeta
    rw [D.entropy_one hc.le hj, D.theta_one hc.le hj]
    field_simp
    rw [Real.sq_sqrt hf.le]
  refine ⟨?_, ?_, he, ?_, ?_⟩
  · rw [(D.entropy_deriv hc hj).deriv]
    positivity
  · rw [D.mass_deriv.deriv, (D.entropy_deriv hc hj).deriv, D.theta_one hc.le hj]
    field_simp
    norm_num
  · unfold Y response
    rw [he, D.entropy_one hc.le hj, (D.entropy_deriv hc hj).deriv,
      (D.theta_deriv hc hc' hj).deriv, ← D.H_one, ← D.L_one]
    unfold zeta
    field_simp
    rw [Real.sq_sqrt hf.le]
    ring
  · rw [D.entropy_one hc.le hj, hj, D.H_one]
    unfold spinSq
    ring

/-- No explicit temperature parameter in the hypotheses. -/
theorem physical (hJ : J ^ 2 < D.H 1 ^ 2) :
    0 < deriv (D.entropy J) 1 ∧ D.theta J 1 = 4 * deriv D.mass 1 / deriv (D.entropy J) 1 ∧
    0 ≤ D.Z J ∧ D.Z J ≤ 1 ∧ D.Z J ≤ D.Y J ∧ D.Y J ≤ cap (D.Z J) ∧
    den (D.Z J) * (D.Y J - 1) ≤ (2 + D.Z J) * (4 * J ^ 2 / D.entropy J 1 ^ 2) := by
  have hh := D.H_pos
  let c := √(1 - J ^ 2 / D.H 1 ^ 2)
  have h : 0 < 1 - J ^ 2 / D.H 1 ^ 2 :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr hJ)
  have hc : 0 < c := Real.sqrt_pos.mpr h
  have hc' : c ≤ 1 := by
    have := Real.sq_sqrt h.le
    change c ^ 2 = _ at this
    nlinarith [div_nonneg (sq_nonneg J) (sq_nonneg (D.H 1))]
  have hj : J ^ 2 = (1 - c ^ 2) * D.H 1 ^ 2 := by
    unfold c
    rw [Real.sq_sqrt h.le]
    field_simp
    ring
  obtain ⟨hp, ht, hz, hy, hs⟩ := D.reduction hc hc' hj
  refine ⟨hp, ht, ?_⟩
  rw [hz, hy, hs]
  exact D.main hc.le hc'

end Data

end ManyChargeHeat
