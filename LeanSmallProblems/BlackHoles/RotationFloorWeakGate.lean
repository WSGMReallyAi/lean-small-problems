module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Tactic

/-! # Exclusion by a plateau and by a run of weak drops

Local speeds are divided by the plateau height in the angle estimate.
The block estimate uses a nonincreasing scale, e.g. height times the
square root of the reference drop.  The hypotheses refer to a putative
trajectory ending at a regular horizon, not to a truncation minimizer.
-/

@[expose] public section
noncomputable section
namespace RotationFloorWeakGate
open Real Set

/-- Normalized shell data on a flat plateau imply that the angle increases
at rate at least one. The strictly positive entry speed is essential. -/
theorem plateauAngle {p u : ℝ → ℝ} {l r : ℝ} (lr : l ≤ r)
    (data : ∀ x ∈ Icc l r, 0 < p x ∧ p x < 1 ∧ 0 ≤ u x ∧
      1 ≤ u x ^ 2 + p x ^ 2 ∧ HasDerivAt p (u x) x) :
    r - l < arcsin (p r) := by
  have d : ∀ x ∈ Icc l r, ∃ v ≥ 1, HasDerivAt (arcsin ∘ p) v x := by
    intro x hx
    obtain ⟨hp, sp, hu, shell, dp⟩ := data x hx
    have den : 0 < √(1 - p x ^ 2) := sqrt_pos.mpr (by nlinarith)
    refine ⟨_, ?_, (hasDerivAt_arcsin (by linarith : p x ≠ -1) sp.ne).comp x dp⟩
    rw [ge_iff_le, div_mul_eq_mul_div, one_mul, le_div_iff₀ den, one_mul]
    exact (sqrt_le_iff.mpr ⟨hu, by linarith⟩)
  choose! v h dv using d
  have rise := (convex_Icc l r).mul_sub_le_image_sub_of_le_deriv
    (f := arcsin ∘ p) (C := 1)
    (fun x hx => (dv x hx).continuousAt.continuousWithinAt)
    (fun x hx => (dv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(dv x (interior_subset hx)).deriv]; exact h x (interior_subset hx))
    l (left_mem_Icc.mpr lr) r (right_mem_Icc.mpr lr) lr
  simp only [Function.comp_apply, one_mul] at rise
  linarith [arcsin_pos.mpr (data l (left_mem_Icc.mpr lr)).1]

/-- If the remaining drop through the horizon is at most the squared sine
of the width, no trajectory can have traversed the plateau. -/
theorem terminalExclusion {p u : ℝ → ℝ} {l r δ : ℝ} (lr : l ≤ r)
    (data : ∀ x ∈ Icc l r, 0 < p x ∧ p x < 1 ∧ 0 ≤ u x ∧
      1 ≤ u x ^ 2 + p x ^ 2 ∧ HasDerivAt p (u x) x)
    (horizon : p r ^ 2 ≤ δ) (weak : δ ≤ sin (r - l) ^ 2) :
    False := by
  have hl := sub_nonneg.mpr lr
  have ha := plateauAngle lr data
  have hm := arcsin_mem_Icc (p r)
  have hs := strictMonoOn_sin ⟨by linarith [pi_pos], ha.le.trans hm.2⟩ hm ha
  obtain ⟨pos, lt, _⟩ := data r (right_mem_Icc.mpr lr)
  rw [sin_arcsin (by linarith) lt.le] at hs
  have hn : 0 ≤ sin (r - l) := sin_nonneg_of_nonneg_of_le_pi hl (by linarith [hm.2, pi_pos])
  exact (not_lt_of_ge (horizon.trans weak)) (pow_lt_pow_left₀ hs hn (by decide : 2 ≠ 0))

/-- The polynomial threshold is uniform over any internal structure of
a block with relative squared drop bounded by r times (d + 2 d²). -/
theorem weakThreshold {r d δ : ℝ} (hd : 0 ≤ d) (ud : d ≤ 1)
    (small : (2 * r + 1 / 3) * d ≤ 1 - r)
    (ratio : δ ≤ r * (d + 2 * d ^ 2)) :
    δ ≤ sin (√d) ^ 2 := by
  have h : δ ≤ d - d ^ 2 / 3 := by
    nlinarith only [ratio, mul_le_mul_of_nonneg_right small hd]
  have z := sq_sqrt hd
  have q : √d ^ 3 = √d * d := by rw [pow_succ' _ 2, z]
  have l : 0 ≤ √d - √d ^ 3 / 6 := by
    rw [q]
    nlinarith [sqrt_nonneg d, mul_nonneg (sqrt_nonneg d) (sub_nonneg.mpr ud)]
  have hsq := pow_le_pow_left₀ l (sin_ge_sub_cube (sqrt_nonneg d)) 2
  apply h.trans
  apply le_trans _ hsq
  rw [q, show (√d - √d * d / 6) ^ 2 = (√d) ^ 2 * (1 - d / 6) ^ 2 by ring, z]
  nlinarith [mul_nonneg hd (sq_nonneg d)]

/-- Normalize the speed gain on a plateau and the loss through the rest
of a block using a scale D that may decrease at its next entrance. -/
theorem normalize {Y Z b D D' P A : ℝ}
    (d : 0 < D) (d' : 0 ≤ D') (decr : D' ≤ D)
    (py : 0 ≤ Y) (pz : 0 ≤ Z) (pb : 0 ≤ b)
    (gain : D * Y + D * b ≤ P)
    (loss : P ^ 2 ≤ (D' * Z) ^ 2 + A * D ^ 2) :
    (Y + b) ^ 2 ≤ Z ^ 2 + A := by
  have h := pow_le_pow_left₀
    (mul_nonneg d.le (add_nonneg py pb)) (show D * (Y + b) ≤ P by rwa [mul_add]) 2
  have q := pow_le_pow_left₀ (mul_nonneg d' pz) (mul_le_mul_of_nonneg_right decr pz) 2
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos d)).mp
  rw [mul_add (D ^ 2) (Z ^ 2), ← mul_pow, ← mul_pow]
  linarith

/-- A weak drop forces a fixed gain of normalized entrance speed. -/
theorem weakStep {Y Z b a c : ℝ} (py : 0 ≤ Y) (pz : 0 ≤ Z)
    (cb : c ≤ b) (weak : a + c ^ 2 ≤ b ^ 2)
    (step : (Y + b) ^ 2 ≤ Z ^ 2 + a) :
    Y + c ≤ Z := by
  by_contra! bad
  nlinarith only [weak, step, mul_le_mul_of_nonneg_right cb py,
    pow_lt_pow_left₀ bad pz (by decide : 2 ≠ 0)]

/-- Add a final zero reading at the horizon. A common upper bound on the
relative losses gives an entrance bound independent of the tail length. -/
theorem tailBound {Y : ℕ → ℝ} {b A B : ℝ} {n : ℕ} (pb : 0 ≤ b) (pB : 0 ≤ B)
    (budget : A ≤ 2 * b * B + b ^ 2) (last : Y n = 0)
    (pos : ∀ j ≤ n, 0 ≤ Y j)
    (step : ∀ j < n, (Y j + b) ^ 2 ≤ Y (j + 1) ^ 2 + A)
    {j : ℕ} (hj : j ≤ n) : Y j ≤ B := by
  induction hj using Nat.decreasingInduction with
  | self => rwa [last]
  | of_succ i hi ih =>
    have z := pow_le_pow_left₀ (pos (i + 1) hi) ih 2
    by_contra! bad
    have q : (B + b) ^ 2 < (Y i + b) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (add_nonneg pB pb) (by decide)
    nlinarith only [q, budget, z, step i hi]

/-- A run of k weak drops blocks every horizon beyond it, irrespective
of the number of later blocks satisfying the common tail estimate. The
indices have been translated so that the run starts at zero. -/
theorem runExclusion {Y : ℕ → ℝ} {b A B a c : ℝ} {k n : ℕ}
    (pb : 0 ≤ b) (pB : 0 ≤ B) (budget : A ≤ 2 * b * B + b ^ 2)
    (last : Y n = 0) (pos : ∀ j ≤ n, 0 ≤ Y j)
    (step : ∀ j < n, (Y j + b) ^ 2 ≤ Y (j + 1) ^ 2 + A)
    (cb : c ≤ b) (weak : a + c ^ 2 ≤ b ^ 2)
    (run : ∀ j < k, (Y j + b) ^ 2 ≤ Y (j + 1) ^ 2 + a)
    (reached : k ≤ n) (long : B < k * c) :
    False := by
  have inc : ∀ i ≤ k, i * c ≤ Y i := by
    intro i hi
    induction i with
    | zero => simpa using pos 0 (Nat.zero_le n)
    | succ j ih =>
      have grow := weakStep (pos j (by omega)) (pos (j + 1) (by omega)) cb weak (run j hi)
      push_cast
      linarith [ih (by omega)]
  exact long.not_ge ((inc k le_rfl).trans (tailBound pb pB budget last pos step reached))

end RotationFloorWeakGate
