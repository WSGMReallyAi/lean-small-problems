module
public import Mathlib.Analysis.Subadditive
public import LeanSmallProblems.BlackHoles.RotationFloorShells

/-! # Pressure for a sequence with bounded additive defect

Apply Mathlib's Fekete lemma to the two sequences C + f and C - f.
The same defect C controls every level, without an asymptotic loss.
-/
@[expose] public section
noncomputable section
namespace RotationFloorPressureLimit
open Set Filter Topology Real

theorem linearUpper {u : ℕ → ℝ} (hu : Subadditive u) (n : ℕ) :
    u (n + 1) ≤ (↑(n + 1) : ℝ) * u 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (hu (n + 1) 1).trans ?_
    rw [Nat.cast_succ, add_mul, one_mul]
    exact add_le_add_left ih _

theorem lowerBound {u v : ℕ → ℝ} (hv : Subadditive v) (h : ∀ n, 0 ≤ u n + v n) :
    BddBelow (range fun n => u n / (n : ℝ)) := by
  refine ⟨min 0 (-v 1), ?_⟩
  rintro _ ⟨n, rfl⟩
  cases n with
  | zero => simp
  | succ n =>
    apply (min_le_right ..).trans
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ↑(n + 1))]
    linarith [linearUpper hv n, h (n + 1)]

theorem oneSide {f : ℕ → ℝ} {C : ℝ}
    (err : ∀ n m, |f (n + m) - f n - f m| ≤ C) :
    ∃ P : ℝ, Tendsto (fun n => f n / (n : ℝ)) atTop (𝓝 P) ∧
      ∀ n : ℕ, n * P ≤ f n + C := by
  have up : Subadditive fun n => f n + C := by
    intro n m
    linarith [(abs_le.mp (err n m)).2]
  have down : Subadditive fun n => C - f n := by
    intro n m
    linarith [(abs_le.mp (err n m)).1]
  have pc : 0 ≤ C := le_trans (abs_nonneg _) (err 0 0)
  have bdd := lowerBound (u := fun n => f n + C) down (fun n => by linarith)
  refine ⟨up.lim, ?_, ?_⟩
  · have vanish : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [add_div, add_sub_cancel_right, sub_zero] using
      (up.tendsto_lim bdd).sub vanish
  intro n
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n
    simp only [Nat.cast_zero, zero_mul]
    linarith [up 0 0]
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < n)).mp (up.lim_le_div bdd h.ne')

/-- The limit exists and the unscaled error is at most C for every n,
including n = 0. -/
theorem pressure {f : ℕ → ℝ} {C : ℝ}
    (err : ∀ n m, |f (n + m) - f n - f m| ≤ C) :
    ∃ P : ℝ, Tendsto (fun n => f n / (n : ℝ)) atTop (𝓝 P) ∧
      ∀ n : ℕ, |f n - n * P| ≤ C := by
  obtain ⟨P, hp, lo⟩ := oneSide err
  have neg : ∀ n m, |-f (n + m) - -f n - -f m| ≤ C := by
    intro n m
    rw [show -f (n + m) - -f n - -f m = -(f (n + m) - f n - f m) by ring, abs_neg]
    exact err n m
  obtain ⟨Q, hq, hi⟩ := oneSide (f := fun n => -f n) neg
  have q : Q = -P := tendsto_nhds_unique hq (by simpa only [neg_div] using hp.neg)
  subst Q
  refine ⟨P, hp, fun n => abs_le.mpr ?_⟩
  constructor <;> linarith [lo n, hi n]

theorem bracket {f : ℕ → ℝ} {P C : ℝ} (bd : ∀ n : ℕ, |f n - n * P| ≤ C)
    {n : ℕ} (hn : 0 < n) :
    (f n - C) / n ≤ P ∧ P ≤ (f n + C) / n := by
  have h : (0 : ℝ) < n := by positivity
  rw [div_le_iff₀ h, le_div_iff₀ h]
  constructor <;> linarith [(abs_le.mp (bd n)).1, (abs_le.mp (bd n)).2]

theorem exponentialBounds {f : ℕ → ℝ} {P C : ℝ} (bd : ∀ n : ℕ, |f n - n * P| ≤ C)
    (n : ℕ) :
    exp (-C) * exp (n * P) ≤ exp (f n) ∧ exp (f n) ≤ exp C * exp (n * P) := by
  rw [← exp_add, ← exp_add, exp_le_exp, exp_le_exp]
  constructor <;> linarith [(abs_le.mp (bd n)).1, (abs_le.mp (bd n)).2]

/-- In particular, the pressure-zero series diverges. -/
theorem summableIff {f : ℕ → ℝ} {P C : ℝ} (bd : ∀ n : ℕ, |f n - n * P| ≤ C) :
    Summable (fun n => exp (f n)) ↔ P < 0 := by
  constructor
  · intro h
    by_contra! hp
    obtain ⟨n, small⟩ := (h.tendsto_atTop_zero.eventually (gt_mem_nhds (exp_pos (-C)))).exists
    have hn : 1 ≤ exp (n * P) := one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg _) hp)
    exact small.not_ge ((le_mul_of_one_le_right (exp_pos _).le hn).trans
      (exponentialBounds bd n).1)
  intro hp
  refine ((RotationFloorShells.geometric (neg_pos.mpr hp)).mul_left (exp C)).of_nonneg_of_le
    (fun _ => (exp_pos _).le) (fun n => ?_)
  simpa only [neg_mul_neg] using (exponentialBounds bd n).2

end RotationFloorPressureLimit
