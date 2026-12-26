module
public import LeanSmallProblems.BlackHoles.RotationFloorStair
public import Mathlib.Tactic

/-! # A scalar comparison for a segment of arbitrary shape
A is an upper barrier for relative potential loss. The variable J
is the loss in squared radial speed. See notes/rotation-trace.md.
-/
@[expose] public section
noncomputable section
namespace RotationFloorTrace
open Set Real

/-- Sufficient pointwise slope for exclusion at positive h.
In this statement P is the rescaled scalar speed. -/
theorem strictSlope {P U A f J v : ℝ}
    (speed : 0 ≤ P) (radial : 1 ≤ U)
    (shell : P ^ 2 = J - f) (gap : A < J)
    (certificate : v ^ 2 ≤ 4 * (A - f)) : v < 2 * U * P := by
  have p : v < 2 * P := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right radial speed]

/-- A strictly positive initial surplus of squared speed survives the
entire passage, even if the comparison ends at the horizon. -/
theorem exclude {P U A f J v : ℝ → ℝ} {L : ℝ} (length : 0 ≤ L)
    (cont : ContinuousOn (fun x => J x - A x) (Icc 0 L))
    (speed : ∀ x ∈ Ico 0 L, 0 ≤ P x)
    (radial : ∀ x ∈ Ico 0 L, 1 ≤ U x)
    (shell : ∀ x ∈ Ico 0 L, P x ^ 2 = J x - f x)
    (slope : ∀ x ∈ Ico 0 L, HasDerivAt J (2 * U x * P x) x)
    (barrier : ∀ x ∈ Ico 0 L, HasDerivAt A (v x) x)
    (cert : ∀ x ∈ Ico 0 L, v x ^ 2 ≤ 4 * (A x - f x))
    (init : A 0 < J 0) (halt : J L ≤ A L) : False := by
  let c := J 0 - A 0
  have h := RotationFloorStair.noDown (f := fun x => J x - A x - c) length
    (cont.sub continuousOn_const) (by simp [c]) (by
      intro x hx eq
      have lt : A x < J x := by dsimp [c] at eq; linarith
      have k := strictSlope (speed x hx) (radial x hx) (shell x hx) lt (cert x hx)
      exact ⟨_, sub_pos.mpr k, ((slope x hx).sub (barrier x hx)).sub_const c⟩)
  dsimp [c] at h
  linarith

/-- For zero h, the comparison remains valid up to an error d².
The cap by A also permits negative f (intermediate peaks). -/
theorem zeroSlope {P U A f J v d : ℝ}
    (speed : 0 ≤ P) (radial : 0 ≤ U) (bound : J ≤ d) (jd : 0 ≤ J)
    (shell : P ^ 2 = J - f) (energy : U ^ 2 = 1 - J)
    (gap : A + d ^ 2 < J)
    (cert : v ^ 2 ≤ 4 * (A - max f 0)) : v < 2 * U * P := by
  have e : (U * P) ^ 2 ≥ J - max f 0 - d ^ 2 := by
    calc
      (U * P) ^ 2 = U ^ 2 * (J - f) := by rw [mul_pow, shell]
      _ ≥ U ^ 2 * (J - max f 0) := by gcongr; exact le_max_left _ _
      _ ≥ J - max f 0 - d ^ 2 := by
        rw [energy]
        nlinarith [mul_nonneg jd (le_max_right f (0 : ℝ))]
  nlinarith only [e, gap, cert, mul_nonneg radial speed]

theorem initialBound {P U A f J v : ℝ → ℝ} {L d : ℝ} (length : 0 ≤ L)
    (cont : ContinuousOn (fun x => J x - A x) (Icc 0 L))
    (speed : ∀ x ∈ Ico 0 L, 0 ≤ P x)
    (radial : ∀ x ∈ Ico 0 L, 0 ≤ U x)
    (bound : ∀ x ∈ Ico 0 L, J x ∈ Icc 0 d)
    (shell : ∀ x ∈ Ico 0 L, P x ^ 2 = J x - f x)
    (energy : ∀ x ∈ Ico 0 L, U x ^ 2 = 1 - J x)
    (slope : ∀ x ∈ Ico 0 L, HasDerivAt J (2 * U x * P x) x)
    (barrier : ∀ x ∈ Ico 0 L, HasDerivAt A (v x) x)
    (cert : ∀ x ∈ Ico 0 L, v x ^ 2 ≤ 4 * (A x - max (f x) 0))
    (halt : J L ≤ A L) : J 0 ≤ A 0 + d ^ 2 := by
  by_contra! big
  let c := J 0 - A 0
  have h := RotationFloorStair.noDown (f := fun x => J x - A x - c) length
    (cont.sub continuousOn_const) (by simp [c]) (by
      intro x hx eq
      have lt : A x + d ^ 2 < J x := by dsimp [c] at eq; linarith
      have k := zeroSlope (speed x hx) (radial x hx) (bound x hx).2 (bound x hx).1
        (shell x hx) (energy x hx) lt (cert x hx)
      exact ⟨_, sub_pos.mpr k, ((slope x hx).sub (barrier x hx)).sub_const c⟩)
  dsimp [c] at h
  nlinarith

/-- Construct a saturated barrier from an arbitrarily shaped trace w. -/
theorem traceDerivative {A w : ℝ → ℝ} {x v : ℝ}
    (dA : HasDerivAt A (2 * w x) x) (dw : HasDerivAt w v x) :
    HasDerivAt (fun s => A s - w s ^ 2) (2 * w x * (1 - v)) x := by
  convert dA.sub (dw.pow 2) using 1
  ring

theorem traceCertificate {A w : ℝ} (h : w ^ 2 ≤ A) :
    (2 * w) ^ 2 ≤ 4 * (A - max (A - w ^ 2) 0) := by
  rw [max_eq_left (sub_nonneg.mpr h)]
  exact le_of_eq (by ring)

end RotationFloorTrace
