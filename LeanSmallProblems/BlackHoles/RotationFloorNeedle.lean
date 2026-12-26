module
public import LeanSmallProblems.BlackHoles.RotationFloorReset

/-! # Narrow smooth troughs and a test for nonextremal passage
See notes/rotation-chord.md for the radial hypotheses and analytic steps.
-/
@[expose] public section
noncomputable section
namespace RotationFloorNeedle
open Set Real Finset

/-- At a previous trough the decayed relative excess lies strictly
inside the energy shell, even at the smallest allowed speed. -/
theorem interior {z v : ℝ} (pz : 0 ≤ z) (uz : z ≤ 1 / 64) (lv : 1 / 4 ≤ v) :
    (1 + z) ^ 2 < 1 + v ^ 2 := by nlinarith

/-- A lower bound on the rise of log V relative to a flat continuation. -/
theorem rebound {d x y : ℝ} (pd : 0 < d) (ux : x ≤ 1 / 16)
    (uy : y ≤ 2 * x * d) : 0 < d / 4 - y / 2 := by nlinarith

/-- W is the nonextremal radial speed with k squared removed.
A positive shot cannot catch the zero shot from below. -/
theorem widening {u W p q : ℝ} (l : 0 < W) (lt : W < u)
    (pq : 0 ≤ q) (diff : q < p) :
    0 < -q / 2 - (-(u / W) * p / 2) := by
  have h := (one_lt_div l).mpr lt
  nlinarith

/-- Positive headroom on the narrow interval at fixed h. -/
theorem passage {V C W δ : ℝ} (pd : 0 < δ) (pw : 0 ≤ W)
    (lt : W + δ ≤ C) (low : C ≤ V) :
    δ ^ 2 ≤ V ^ 2 - W ^ 2 := by nlinarith

theorem gapLower {d w f e r s m n : ℝ} (pd : 0 < d) (pw : 0 < w)
    (pf : f ≤ 1) (pr : r ≤ 1)
    (sep : e + 5 ≤ s)
    (high : m - w = d * w * exp (-e - f - r))
    (low : n - w ≤ d * w * exp (-s)) :
    d * w / 2 * exp (-2) ≤ exp e * (m - n) := by
  have a : exp (-e - 2) ≤ exp (-e - f - r) := exp_le_exp.mpr (by linarith)
  have b : 2 * exp (-s) ≤ exp (-e - 2) := by
    have h := exp_le_exp.mpr (show -s + 1 ≤ -e - 2 by linarith)
    rw [exp_add] at h
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (exp_pos (-s)).le]
  have eq : exp (-2) = exp e * exp (-e - 2) := by
    rw [← exp_add]
    congr 1
    ring
  have p : 0 ≤ d * w := by positivity
  have h : d * w / 2 * exp (-e - 2) ≤ m - n := by
    nlinarith only [low, high, mul_le_mul_of_nonneg_left a p, mul_le_mul_of_nonneg_left b p]
  rw [eq]
  nlinarith only [mul_le_mul_of_nonneg_left h (exp_pos e).le]

theorem divergent {e g : ℕ → ℝ} {a : ℝ} (pa : 0 < a)
    (bound : ∀ i, a ≤ exp (e i) * g i) :
    ¬ Summable (fun i => exp (e i / 2) * √(g i)) := by
  intro h
  have s : Summable (fun _ : ℕ => √a) := by
    refine Summable.of_nonneg_of_le (fun i => sqrt_nonneg _) (fun i => ?_) h
    have t := sqrt_le_sqrt (bound i)
    rwa [sqrt_mul (exp_pos _).le, ← exp_half] at t
  obtain ⟨i, hi⟩ := (s.tendsto_atTop_zero.eventually (gt_mem_nhds (sqrt_pos.mpr pa))).exists
  exact (lt_irrefl _ hi)

end RotationFloorNeedle
