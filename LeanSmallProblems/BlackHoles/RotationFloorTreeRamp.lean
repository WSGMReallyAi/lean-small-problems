module
public import LeanSmallProblems.BlackHoles.RotationFloorTreeScale

/-! # Small total potential drop with a prescribed far-field matrix
The geometric reconstruction and smooth local inversion are in
notes/rotation-tree.md.
-/
@[expose] public section
noncomputable section
namespace RotationFloorTreeRamp
open RotationFloorTreeScale

theorem backward {t r d Y Z X : ℝ} (pt : 0 ≤ t) (ut : t ≤ a)
    (step : t ^ 2 ≤ r) (small : d ≤ r ^ 2)
    (py : 0 ≤ Y) (uy : Y ≤ 4 * t ^ 2)
    (bridge : Z ≤ t * Y ^ 2) (entry : X ≤ r ^ 2 + 2 * d + Z / 2) :
    X ≤ 4 * r ^ 2 := by
  have pr := (sq_nonneg t).trans step
  have u : 8 * t ≤ 1 := by unfold a at ut; linarith
  have l : Z ≤ t * (4 * r) ^ 2 := by
    apply bridge.trans
    have hh : Y ≤ 4 * r := by linarith
    gcongr
  linarith [mul_le_mul_of_nonneg_right u (sq_nonneg r)]

theorem start {d Y Z X : ℝ} (pd : 0 ≤ d) (ud : d ≤ a)
    (py : 0 ≤ Y) (uy : Y ≤ 4 * d ^ 2)
    (bridge : Z ≤ d * Y ^ 2) (entry : X ≤ 2 * d + Z / 2) :
    X ≤ 5 / 2 * d := by
  have small := pow_le_pow_left₀ pd ud 2
  have one : Y ≤ 1 := by unfold a at small; linarith
  have l := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ py one 2) pd
  linarith

theorem telescope {r t d : ℝ} (pd : 0 ≤ d) (step : t ^ 2 ≤ r) :
    d * t * t ≤ d * r := by
  rw [mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_left step pd

theorem terminal {r t d e : ℝ} (pd : 0 ≤ d) (pr : 0 ≤ r)
    (pt : 0 ≤ t) (ut : t ≤ a) (carry : e * t ≤ d * r) :
    t ^ 4 * e ≤ a ^ 3 * r * d := by
  calc
    _ = t ^ 3 * (e * t) := by ring
    _ ≤ t ^ 3 * (d * r) := by gcongr
    _ ≤ a ^ 3 * (d * r) := by gcongr
    _ = _ := by ring

theorem attenuation {r Y G : ℝ} (pr : 0 ≤ r) (ur : r ≤ a)
    (speed : Y ≤ 4 * r ^ 2) (late : G ≤ a ^ 3 * r) :
    4 * max Y G ≤ r / 1000 := by
  have h := mul_le_mul_of_nonneg_right ur pr
  rcases le_total Y G with l|l
  · rw [max_eq_right l]; norm_num [a] at *; linarith
  · rw [max_eq_left l]; norm_num [a] at *; linarith

/-- If the squared response to every perturbation agrees, the two linear
forms must agree up to one global sign. -/
theorem chargeBoundary {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q p : E →ₗ[ℝ] ℝ) :
    (∀ v, q v ^ 2 = p v ^ 2) ↔ q = p ∨ q = -p := by
  constructor
  · intro h
    by_cases eq : ∀ v, q v = p v
    · exact Or.inl (LinearMap.ext eq)
    push Not at eq
    obtain ⟨x, hx⟩ := eq
    have neg : q x = -p x := (sq_eq_sq_iff_eq_or_eq_neg.mp (h x)).resolve_left hx
    have nz : p x ≠ 0 := by intro hh; apply hx; linarith
    right
    apply LinearMap.ext
    intro v
    change q v = -p v
    have e := h (x + v)
    rw [map_add, map_add, neg] at e
    have z : p x * (q v + p v) = 0 := by nlinarith only [h v, e]
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp z).resolve_left nz)
  · rintro (rfl | rfl) v
    · rfl
    · simp

theorem balancedFloor {energy base cross residual : ℝ}
    (formula : energy = residual + 2 * cross)
    (atBase : base = 2 * cross) (pos : 0 ≤ residual) :
    base ≤ energy := by linarith

end RotationFloorTreeRamp
