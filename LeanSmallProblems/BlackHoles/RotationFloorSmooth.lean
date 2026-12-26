module
public import LeanSmallProblems.BlackHoles.RotationFloorReserve
public import LeanSmallProblems.BlackHoles.RotationFloorInsert

/-! # Smoothing without losing mass targets
The reserve bound is stable under a sufficiently small error in the
first terminal value. The other terminal value only needs an upper bound.
See notes/rotation-trace.md.
-/
@[expose] public section
noncomputable section
namespace RotationFloorSmooth
open Set Real

/-- Scaling a normalized profile to height D and length L.
A is the unscaled integrated trace and k its final value. -/
theorem scale {D k L A w : ℝ} (pd : 0 < D) (pk : 0 < k) (pl : 0 < L)
    (length : D ≤ k * L ^ 2) :
    (D / k * (2 * w) / L) ^ 2 ≤
      4 * (D / k * A - D / k * (A - w ^ 2)) := by
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left length (sq_nonneg w),
    mul_le_mul_of_nonneg_left length (show 0 ≤ D * w ^ 2 by positivity)]

/-- A narrow step has strictly positive height and beats the chord test. -/
theorem micro {L k : ℝ} (p : 0 < L) (u : L < 1)
    (h : (sin L / L) ^ 2 < k) (hk : k ≤ 1) :
    0 < k * L ^ 2 ∧ k * L ^ 2 < 1 ∧ √(1 - k * L ^ 2) < cos L := by
  rw [div_pow, div_lt_iff₀ (by positivity : 0 < L ^ 2)] at h
  have t : k * L ^ 2 < 1 := by nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg L)]
  refine ⟨by nlinarith [sq_nonneg (sin L)], t, ?_⟩
  exact sqrt_lt' (cos_pos_of_mem_Ioo (by constructor <;> linarith [two_le_pi]))
    |>.mpr (by linarith [sin_sq_add_cos_sq L])

/-- Robust reserve under smoothing. The reference values X,Z are the
straight-chord outputs. A positive lower bound on X-Z is used even
near saturation. -/
theorem perturb {x z X Z : ℝ} (ideal : 1 - X ≤ 299 / 25 * (X - Z))
    (error : 500 * (X - x) ≤ X - Z) (second : z ≤ Z) (gap : Z ≤ X) :
    1 - x ≤ 1199 / 100 * (x - z) := by
  linarith

theorem propagate {G : ℝ → ℝ} (inc : MonotoneOn G (Icc 0 1))
    (conc : ConcaveOn ℝ (Icc 0 1) G) {x z : ℝ} (hx : x ≤ 1)
    (hz : 0 ≤ z) (step : 1 - x ≤ 1199 / 100 * (x - z)) :
    G 1 - G x ≤ 1199 / 100 * (G x - G z) := by
  have h : z ∈ Icc (0 : ℝ) 1 := ⟨hz, by linarith⟩
  have a := conc.2 (right_mem_Icc.mpr zero_le_one) h
    (show (0 : ℝ) ≤ 100 / 1299 by norm_num) (show (0 : ℝ) ≤ 1199 / 1299 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul] at a
  have b := inc (show 100 / 1299 * 1 + 1199 / 1299 * z ∈ Icc (0 : ℝ) 1 from
    ⟨by linarith, by linarith⟩) (show x ∈ Icc (0 : ℝ) 1 from
    ⟨by linarith, hx⟩) (by linarith)
  linarith

/-- The unspent fraction restores the same 1/12 threshold. -/
theorem renew {G : ℝ → ℝ} (inc : MonotoneOn G (Icc 0 1))
    (conc : ConcaveOn ℝ (Icc 0 1) G) {x z X Z old goal : ℝ}
    (hx : x ≤ 1) (hz : 0 ≤ z)
    (ideal : 1 - X ≤ 299 / 25 * (X - Z))
    (error : 500 * (X - x) ≤ X - Z) (second : z ≤ Z) (gap : Z ≤ X)
    (hit : G x = goal) (spent : 1200 * (old - G 1) ≤ old - goal) :
    old - goal ≤ 12 * (goal - G z) := by
  have a := propagate inc conc hx hz (perturb ideal error second gap)
  rw [hit] at a
  linarith

theorem land {G f : ℝ → ℝ} {a b C old goal : ℝ}
    (ab : a ≤ b) (cont : ContinuousOn (fun t => G (f t)) (Icc a b))
    (left : G (f a) ≤ goal) (lip : G 1 - G (f b) ≤ C * (1 - f b))
    (accuracy : 2 * (C * (1 - f b)) < old - goal)
    (spent : 1200 * (old - G 1) ≤ old - goal) (lt : goal < old) :
    ∃ t ∈ Icc a b, G (f t) = goal :=
  intermediate_value_Icc ab cont
    (show goal ∈ Icc (G (f a)) (G (f b)) from ⟨left, by linarith⟩)

end RotationFloorSmooth
