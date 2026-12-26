module
public import LeanSmallProblems.BlackHoles.RotationFloorSeparation

/-! # Relative-gap transport with a non-common shell
D and S are the difference and the sum. P is the speed sum.
A correction to the logarithmic derivative is allowed to have
either sign. No small angular momentum is used in this comparison.
-/
@[expose] public section
noncomputable section
namespace RotationFloorDefect
open Real Set

theorem identity {D S P b c E L R : ℝ}
    (pd : 0 < D) (ps : 0 < S) (pp : 0 < P)
    (balance : (2 * (b - L)) * P = D * S - E) (speed : 2 * (c - R) = -P) :
    b / D - c / S = 1 + (S - P) ^ 2 / (2 * S * P) -
      E / (2 * D * P) + L / D - R / S := by
  field_simp
  linear_combination S * balance - D * P * speed

theorem transport {D S F v z r : ℝ → ℝ} {a b : ℝ} (ab : a < b)
    (cd : ContinuousOn D (Icc a b)) (cs : ContinuousOn S (Icc a b))
    (cf : ContinuousOn F (Icc a b))
    (pd : ∀ x ∈ Icc a b, 0 < D x) (ps : ∀ x ∈ Icc a b, 0 < S x)
    (dd : ∀ x ∈ Ioo a b, HasDerivAt D (v x) x)
    (ds : ∀ x ∈ Ioo a b, HasDerivAt S (z x) x)
    (df : ∀ x ∈ Ioo a b, HasDerivAt F (r x) x)
    (ineq : ∀ x ∈ Ioo a b, 1 ≤ v x / D x - z x / S x + r x) :
    D a / S a ≤ D b / S b * exp (-(b - a) + (F b - F a)) := by
  obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope
    (fun t => log (D t) - log (S t) + F t) (fun t => v t / D t - z t / S t + r t) ab
    (((cd.log (fun t ht => (pd t ht).ne')).sub
      (cs.log (fun t ht => (ps t ht).ne'))).add cf)
    (fun t ht => (((dd t ht).log (pd t (Ioo_subset_Icc_self ht)).ne').sub
      ((ds t ht).log (ps t (Ioo_subset_Icc_self ht)).ne')).add (df t ht))
  have k := ineq x hx
  rw [e, le_div_iff₀ (sub_pos.mpr ab)] at k
  have l := left_mem_Icc.mpr ab.le
  have h := right_mem_Icc.mpr ab.le
  have d := div_pos (pd b h) (ps b h)
  apply (log_le_log_iff (div_pos (pd a l) (ps a l)) (mul_pos d (exp_pos _))).mp
  rw [log_mul d.ne' (exp_pos _).ne', log_exp, log_div (pd a l).ne' (ps a l).ne',
    log_div (pd b h).ne' (ps b h).ne']
  linarith

/-- The optical factor is a lower bound on the secant amplification.
u and p are on the lower mass branch. -/
theorem optical {w u q p : ℝ} (d : 0 < w - u) (pu : 0 ≤ u)
    (pq : 0 ≤ q) (pp : 0 < p) (shell : w ^ 2 + q ^ 2 = u ^ 2 + p ^ 2) :
    u / (2 * p) ≤ (p - q) / 2 / (w - u) := by
  have m : q ≤ p := by nlinarith
  have eq : (p - q) * (p + q) = (w - u) * (w + u) := by nlinarith
  have h : 0 < p + q := by positivity
  have t : (p - q) / 2 / (w - u) = (w + u) / (2 * (p + q)) := by
    field_simp
    linarith
  rw [t]
  field_simp
  nlinarith

/-- Even a positive logarithmic derivative need not survive a small
absolute shell error. S=P=4 and E=12d here. -/
theorem reverse {d : ℝ} (pd : 0 < d) :
    ∃ v z E : ℝ, E = 12 * d ∧ 2 * v * 4 = d * 4 - E ∧
      2 * z = -4 ∧ v / d - z / 4 = -(1 / 2) := by
  refine ⟨-d, -2, 12 * d, rfl, by ring, by norm_num, ?_⟩
  rw [neg_div, div_self pd.ne']
  norm_num

end RotationFloorDefect
