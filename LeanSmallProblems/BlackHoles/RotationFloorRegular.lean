module
public import LeanSmallProblems.BlackHoles.RotationFloorScreen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # All positive powers from control near the earlier endpoints
The radii may decrease with the height. No assumption is imposed
on the ratio of the terminal deficit to the height loss.
-/
@[expose] public section
noncomputable section
namespace RotationFloorRegular
open Set Real Finset

theorem budget {C d p : ℝ} (pc : 0 < C) (pd : 0 < d) (ud : d < 1) (pp : 0 < p) :
    min p 1 * (C ^ p * d) ≤ C ^ p - (C * (1 - d)) ^ p := by
  rw [mul_rpow pc.le (by linarith : 0 ≤ 1 - d)]
  have fit : (1 - d) ^ p ≤ 1 - min p 1 * d := by
    rcases le_total p 1 with h | h
    · rw [min_eq_left h]
      simpa [sub_eq_add_neg] using
        rpow_one_add_le_one_add_mul_self (s := -d) (by linarith) pp.le h
    · rw [min_eq_right h, one_mul]
      exact (rpow_le_rpow_of_exponent_ge (by linarith : 0 < 1 - d)
        (by linarith) h).trans_eq (rpow_one _)
  nlinarith only [mul_le_mul_of_nonneg_left fit (rpow_nonneg pc.le p)]

theorem powers {C d g : ℕ → ℝ} (pc : ∀ i, 0 < C i)
    (drop : ∀ i, 0 < d i ∧ d i < 1) (step : ∀ i, C (i + 1) = C i * (1 - d i))
    (pg : ∀ i, 0 ≤ g i)
    (small : ∀ m : ℕ, 0 < m → ∃ A : ℝ, 0 < A ∧
      ∀ i, g i ≤ A * √(C i) * d i ^ m)
    {p : ℝ} (pp : 0 < p) : Summable (fun i => g i ^ p) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / p)
  obtain ⟨A, pa, h⟩ := small m (by exact_mod_cast (show (0 : ℝ) < m by
    exact lt_trans (by positivity) hm))
  have u : 0 < p / 2 := by positivity
  have t : 0 < min (p / 2) 1 := by positivity
  let B := A ^ p / min (p / 2) 1
  have bp : 0 ≤ B := by unfold B; positivity
  apply summable_of_sum_range_le (c := B * C 0 ^ (p / 2)) (fun i => rpow_nonneg (pg i) p)
  intro n
  calc
    _ ≤ ∑ i ∈ range n, B * (C i ^ (p / 2) - C (i + 1) ^ (p / 2)) := by
      apply sum_le_sum
      intro i _
      obtain ⟨pd, ud⟩ := drop i
      have h1 := rpow_le_rpow (pg i) (h i) pp.le
      rw [mul_rpow (by positivity) (by positivity), mul_rpow pa.le (by positivity),
        sqrt_eq_rpow, ← rpow_mul (pc i).le, ← rpow_natCast_mul pd.le,
        show 1 / 2 * p = p / 2 by ring] at h1
      have h2 := rpow_le_rpow_of_exponent_ge pd ud.le ((div_lt_iff₀ pp).mp hm).le
      rw [rpow_one] at h2
      refine h1.trans ((mul_le_mul_of_nonneg_left h2
        (mul_nonneg (rpow_nonneg pa.le _) (rpow_nonneg (pc i).le _))).trans ?_)
      rw [step, mul_assoc]
      unfold B
      rw [div_mul_eq_mul_div, le_div_iff₀ t]
      nlinarith only [mul_le_mul_of_nonneg_left (budget (pc i) pd ud u) (rpow_nonneg pa.le p)]
    _ ≤ _ := by
      rw [← Finset.mul_sum, sum_range_sub' (fun i => C i ^ (p / 2))]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (rpow_nonneg (pc n).le _)) bp

theorem gap {C d g a e A : ℝ} {D v q : ℝ → ℝ} {m : ℕ} (pm : 0 < m)
    (pc : 0 < C) (pd : 0 < d) (ud : d < 1) (pa : 0 < A)
    (ae : a < e) (radius : √C ≤ A * (e - a) ^ (2 * m))
    (prior : g ≤ C * D a)
    (cont : ContinuousOn D (Icc a e))
    (size : ∀ x ∈ Icc a e, 0 < D x ∧ D x ≤ d)
    (der : ∀ x ∈ Ioo a e, HasDerivAt D (v x) x)
    (ineq : ∀ x ∈ Ioo a e, 0 < v x ∧ D x ≤ v x * (4 * q x + 2 * √(D x)))
    (flat : ∀ x ∈ Ioo a e, 8 * (2 * m : ℝ) * q x ≤ e - x) :
    g ≤ A * (4 * (2 * m : ℝ)) ^ (2 * m) * √C * d ^ m := by
  have eq : 2 * m - 1 + 1 = 2 * m := by omega
  have er : ((2 * m - 1 : ℕ) : ℝ) + 1 = 2 * m := by
    exact_mod_cast eq
  have low := RotationFloorScreen.uniform (2 * m - 1) pd ae.le cont size der ineq
    (by rw [er]; exact flat)
  rw [er, eq, mul_pow, pow_mul (√d), sq_sqrt pd.le] at low
  have u := mul_le_of_le_one_right (by positivity : 0 ≤ (4 * (2 * m : ℝ)) ^ (2 * m) * d ^ m)
    ud.le
  have b := low.trans u
  have k := mul_le_mul_of_nonneg_right radius (size a (left_mem_Icc.mpr ae.le)).1.le
  calc
    g ≤ √C * (√C * D a) := by rw [← mul_assoc, ← sq, sq_sqrt pc.le]; exact prior
    _ ≤ √C * (A * ((e - a) ^ (2 * m) * D a)) := by
      rw [← mul_assoc A]
      exact mul_le_mul_of_nonneg_left k (sqrt_nonneg _)
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ √C * A by positivity)]

/-- The windows and their constants may depend on the desired power.
The functions D and q live on the original scalar coordinate. -/
theorem byWindows {C d g e : ℕ → ℝ} {D v q : ℕ → ℝ → ℝ}
    (pc : ∀ i, 0 < C i) (drop : ∀ i, 0 < d i ∧ d i < 1)
    (step : ∀ i, C (i + 1) = C i * (1 - d i)) (pg : ∀ i, 0 ≤ g i)
    (windows : ∀ m : ℕ, 0 < m → ∃ A : ℝ, 0 < A ∧ ∀ i, ∃ a < e i,
      √(C i) ≤ A * (e i - a) ^ (2 * m) ∧ g i ≤ C i * D i a ∧
      ContinuousOn (D i) (Icc a (e i)) ∧
      (∀ x ∈ Icc a (e i), 0 < D i x ∧ D i x ≤ d i) ∧
      (∀ x ∈ Ioo a (e i), HasDerivAt (D i) (v i x) x) ∧
      (∀ x ∈ Ioo a (e i), 0 < v i x ∧
        D i x ≤ v i x * (4 * q i x + 2 * √(D i x))) ∧
      ∀ x ∈ Ioo a (e i), 8 * (2 * m : ℝ) * q i x ≤ e i - x)
    {p : ℝ} (pp : 0 < p) : Summable (fun i => g i ^ p) := by
  refine powers pc drop step pg ?_ pp
  intro m pm
  obtain ⟨A, pa, h⟩ := windows m pm
  refine ⟨A * (4 * (2 * m : ℝ)) ^ (2 * m), by positivity, ?_⟩
  intro i
  obtain ⟨a, lt, r, t, c, s, u, k, f⟩ := h i
  exact gap pm (pc i) (drop i).1 (drop i).2 pa lt r t c s u k f

end RotationFloorRegular
