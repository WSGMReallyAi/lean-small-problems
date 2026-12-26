module
public import Mathlib.Analysis.PSeries
public import LeanSmallProblems.BlackHoles.RotationFloorPacking

/-! # Pairwise feasibility does not impose common-orbit compatibility
A family of abstract cuts for all pairs simultaneously. These are
numeric certificates only, not realizations by field equations.
-/
@[expose] public section
noncomputable section
namespace RotationFloorAbstractCut
open Real Set Finset RotationFloorPacking

theorem synthetic {H J e g : ℝ} (ph : 0 < H) (pj : 0 < J) (jh : J < H)
    (small : H ≤ 1 / 2) (pg : 0 ≤ g)
    (gap : 4 * exp (e ^ 2) * g ≤ (H - J) ^ 2) :
    Nonempty (Cut H J e g) := by
  have h : 1 / 4 ≤ -log H := by
    have t := log_le_sub_one_of_pos ph
    linarith
  refine ⟨⟨exp (e ^ 2), e, H + J, (H - J) ^ 2 / (4 * H), exp_pos _,
    ⟨by linarith, by linarith⟩, ?_, ?_, ?_, ?_⟩⟩
  · field_simp
    ring
  · rw [le_div_iff₀ (exp_pos _), le_div_iff₀ (by positivity : 0 < 4 * H)]
    nlinarith only [gap, mul_le_mul_of_nonneg_left (show H ≤ 1 by linarith)
      (show 0 ≤ exp (e ^ 2) * g by positivity)]
  · intro s ps
    rw [log_exp]
    nlinarith only [ps, mul_le_mul_of_nonneg_left h (sq_nonneg s), sq_nonneg (e - s / 2)]
  · intro lt
    exact (lt_irrefl e lt).elim

/-- Combining any number of gaps preserves the quadratic estimate. -/
theorem merge {a b c x y t u : ℝ} (ab : b ≤ a) (bc : c ≤ b) (y0 : 0 ≤ y)
    (tu : t ≤ u) (first : t * x ≤ (a - b) ^ 2)
    (second : u * y ≤ (b - c) ^ 2) : t * (x + y) ≤ (a - c) ^ 2 := by
  nlinarith only [first, second, mul_le_mul_of_nonneg_right tu y0,
    mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr bc)]

theorem allPairs {H e m : ℕ → ℝ}
    (ph : ∀ i, 0 < H i) (small : ∀ i, H i ≤ 1 / 2)
    (decr : StrictAnti H) (mass : Antitone m) (e0 : ∀ i, 0 ≤ e i) (inc : Monotone e)
    (localGap : ∀ i, 4 * exp (e i ^ 2) * (m i - m (i + 1)) ≤ (H i - H (i + 1)) ^ 2)
    (i j : ℕ) (lt : i < j) :
    Nonempty (Cut (H i) (H j) (e i) (m i - m j)) := by
  refine synthetic (ph i) (ph j) (decr lt) (small i) (sub_nonneg.mpr (mass lt.le)) ?_
  induction j, lt using Nat.le_induction with
  | base => exact localGap i
  | succ k h ih =>
    have le : i ≤ k := by omega
    have a := merge (decr.antitone le) (decr.antitone (Nat.le_succ k))
      (sub_nonneg.mpr (mass (Nat.le_succ k)))
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (pow_le_pow_left₀ (e0 i) (inc le) 2))
        (by norm_num : (0 : ℝ) ≤ 4)) ih (localGap k)
    rwa [sub_add_sub_cancel] at a

/-- A lower bound arbitrarily close to the inverse square suffices
for divergence of every power strictly below one half. -/
theorem barrier {g : ℕ → ℝ}
    (lower : ∀ a : ℝ, 2 < a → ∀ᶠ (i : ℕ) in Filter.atTop, (i : ℝ) ^ (-a) ≤ g i)
    {p : ℝ} (pp : 0 < p) (half : p < 1 / 2) :
    ¬ Summable (fun i => g i ^ p) := by
  intro sum
  have t := lower (1 / p) ((lt_div_iff₀ pp).mpr (by linarith))
  obtain ⟨N, bound⟩ := Filter.eventually_atTop.1 t
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff (N + 1)).mp
  apply ((summable_nat_add_iff (N + 1)).mpr sum).of_nonneg_of_le
    (by intro i; positivity)
  intro i
  have hi : 0 < ((i + (N + 1) : ℕ) : ℝ) := by positivity
  have h := rpow_le_rpow (rpow_nonneg hi.le _) (bound (i + (N + 1)) (by omega)) pp.le
  rw [← rpow_mul hi.le, show -(1 / p) * p = -1 by field_simp,
    rpow_neg_one, ← one_div] at h
  exact h

end RotationFloorAbstractCut
