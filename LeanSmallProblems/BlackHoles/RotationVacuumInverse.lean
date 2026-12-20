module
public import LeanSmallProblems.BlackHoles.RotationBranch
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! # A radial supersolution for all exterior dimensions and a common inverse criterion -/
@[expose] public section
noncomputable section
namespace RotationVacuumInverse

def flux (a d r : ℝ) := -d * (r ^ (a - d) - r ^ (-d))

theorem geometric_flux (a d : ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ (a + 1) * (1 - r ^ (-a)) * (-d * r ^ (-d - 1)) = flux a d r := by
  have h : r ^ (a - d) = r ^ (a + 1) * r ^ (-d - 1) := by
    rw [← Real.rpow_add hr]; ring_nf
  have k : r ^ (-d) = r ^ (a + 1) * r ^ (-a) * r ^ (-d - 1) := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr]; ring_nf
  unfold flux
  rw [h, k]
  ring

theorem flux_derivative (a d : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (flux a d)
      (-d * (a - d + d * r ^ (-a)) * r ^ (a - d - 1)) r := by
  have h := ((Real.hasDerivAt_rpow_const (p := a - d) (Or.inl hr.ne')).sub
    (Real.hasDerivAt_rpow_const (p := -d) (Or.inl hr.ne'))).const_mul (-d)
  have k : r ^ (-d - 1) = r ^ (-a) * r ^ (a - d - 1) := by
    rw [← Real.rpow_add hr]; ring_nf
  convert h using 1
  · rfl
  rw [k]
  ring

theorem barrier {a d r : ℝ} (hd : 0 < d) (ha : d < a) (hr : 0 < r) :
    0 < d * (a - d) * r ^ (-d - 2) ∧
    d * (a - d) * r ^ (-d - 2) ≤ -(deriv (flux a d) r) / r ^ (a + 1) := by
  rw [(flux_derivative a d hr).deriv, le_div_iff₀ (by positivity),
    mul_assoc (d * (a - d)) _ (r ^ (a + 1)),
    ← Real.rpow_add hr, show -d - 2 + (a + 1) = a - d - 1 by ring]
  constructor
  · have := sub_pos.mpr ha
    positivity
  have h : 0 ≤ d ^ 2 * r ^ (-a) * r ^ (a - d - 1) := by positivity
  linarith

theorem common_weight {a : ℝ} (ha : 1 ≤ a) :
    a / 2 < 3 * a / 4 ∧ 3 * a / 4 < a ∧
    3 / 16 ≤ 3 * a / 4 * (a - 3 * a / 4) := by
  constructor
  · linarith
  constructor <;> nlinarith

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- L is the connection Laplacian and V is a compact lower-order correction. -/
theorem inverse (L : X ≃L[ℝ] Y) (V : X →L[ℝ] Y) (hc : IsCompactOperator V)
    (hz : ∀ x, L x + V x = 0 → x = 0) :
    ∃ A : X ≃L[ℝ] Y, ∀ x, A x = L x + V x := by
  let K := L.symm.toContinuousLinearMap.comp (-V)
  have hk : IsCompactOperator K :=
    (show IsCompactOperator (⇑(-V)) from hc.neg).clm_comp L.symm.toContinuousLinearMap
  have he (x : X) : L (K x) = -(V x) := by simp [K]
  have hn : ∀ x, K x = x → x = 0 := by
    intro x hx
    apply hz
    have e := he x
    rw [hx] at e
    exact eq_neg_iff_add_eq_zero.mp e
  obtain ⟨P, hp⟩ := RotationBranch.fredholm hk hn
  refine ⟨P.trans L, fun x => ?_⟩
  have hx : P x = x - K x := DFunLike.congr_fun hp x
  rw [ContinuousLinearEquiv.trans_apply, hx, map_sub, he, sub_neg_eq_add]

end RotationVacuumInverse
