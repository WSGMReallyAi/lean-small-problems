module
public import LeanSmallProblems.BlackHoles.RotationAbsorb
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # A radial Riccati inequality for the first coupling -/
@[expose] public section
noncomputable section
namespace RotationRadialGap

def d (b t : ℝ) := (1 - t) * (1 - b * t)
def p (t : ℝ) := 497 / 2000 - 155 / 1000 * t - 52 / 1000 * t ^ 2 - 13 / 1000 * t ^ 3
def flux (t : ℝ) := (1 - t) * (1 / t + p t)
def rate (t : ℝ) := -(1 / t + p t) +
    (1 - t) * (-(1 / t ^ 2) - 155 / 1000 - 104 / 1000 * t - 39 / 1000 * t ^ 2)
def target (t : ℝ) :=
  113 / 100 * (1 + 362 / 1000 * t ^ 2 * d (1 / 2) t) - 14 / 100 * t ^ 2

theorem derivative {t : ℝ} (ht : 0 < t) : HasDerivAt flux (rate t) t := by
  unfold flux rate p
  convert ((hasDerivAt_id' t).const_sub 1).mul
    (((hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id' t) ht.ne').add
      (((((hasDerivAt_id' t).const_mul (155/1000 : ℝ)).const_sub (497/2000 : ℝ)).sub
        (((hasDerivAt_id' t).pow 2).const_mul (52/1000 : ℝ))).sub
        (((hasDerivAt_id' t).pow 3).const_mul (13/1000 : ℝ)))) using 1
  dsimp
  ring

def gap (t : ℝ) :=
  (74991 * (1-t)^7 + 893804 * t * (1-t)^6 + 2045381 * t^2 * (1-t)^5 +
   57943268 / 25 * t^3 * (1-t)^4 + 10660844 / 5 * t^4 * (1-t)^3 +
   38618136 / 25 * t^5 * (1-t)^2 + 14489534 / 25 * t^6 * (1-t) +
   76538 * t^7) / 4000000

theorem identity {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    (-rate t - flux t ^ 2 / d (503 / 1000) t - target t) * (1 - 503 / 1000 * t) = gap t := by
  have h1 : 0 < 1-t := by linarith
  have h2 : 0 < 1 - 503 / 1000 * t := by linarith
  have h3 : 0 < 1000 - t*503 := by linarith
  have h4 : 0 < 1000 - 503*t := by linarith
  unfold rate flux p target d gap
  field_simp
  ring

theorem strict {t b : ℝ} (ht : 0 < t) (hu : t < 1) (hb : b ≤ 503 / 1000) :
    target t < -rate t - flux t ^ 2 / d b t := by
  have h1 : 0 < 1-t := by linarith
  have h2 : 0 < 1 - 503 / 1000 * t := by linarith
  have h3 : 0 < d (503 / 1000) t := mul_pos h1 h2
  have h4 : d (503 / 1000) t ≤ d b t := by
    unfold d
    exact mul_le_mul_of_nonneg_left (by nlinarith) h1.le
  have hg : 0 < gap t := by unfold gap; positivity
  rw [← identity ht hu] at hg
  have h5 := pos_of_mul_pos_left hg h2.le
  linarith [div_le_div_of_nonneg_left (sq_nonneg (flux t)) h3 h4]

/-- One component of the shifted radial derivative. The cross term
uses the skew cancellation when summed over components. -/
theorem square {D : ℝ} (hd : 0 < D) (v f z : ℝ) :
    2*f*z*v - f^2/D*z^2 ≤ D*v^2 := by
  field_simp
  nlinarith [sq_nonneg (D*v-f*z)]

theorem geometry {P : ℝ} (h : 1.3316 < P) (hu : P < 1.3317) :
    1/2 ≤ (2-P)/P ∧ (2-P)/P ≤ 503 / 1000 ∧
    0.6 < (4/5)/P ∧ ((4/5)/P)^2 ≤ 0.362 ∧
    0.14 ≤ ((1/2)/P)^2 ∧ 8*((1/2)/P)^2 ≤ 1.13 := by
  have hp : 0 < P := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> nlinarith

end RotationRadialGap
