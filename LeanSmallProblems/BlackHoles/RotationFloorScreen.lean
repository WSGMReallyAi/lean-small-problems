module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

/-! # Transmission of a small deficit across a smooth endpoint
Put D = w - u and let q and p be the two normalized scalar speeds.
Only the terminal value of D enters the estimates on a whole interval.
-/
@[expose] public section
noncomputable section
namespace RotationFloorScreen
open Set Real

theorem speed {D w u q p : ℝ} (pd : 0 < D) (pq : 0 ≤ q)
    (large : 1 ≤ w + u) (diff : D = w - u)
    (shell : w ^ 2 + q ^ 2 = u ^ 2 + p ^ 2) :
    p + q ≤ (w + u) * (2 * q + √D) := by
  let b := w + u
  have bp : 0 ≤ b := zero_le_one.trans large
  have k : p ^ 2 = q ^ 2 + b * D := by unfold b; rw [diff]; nlinarith
  have v : p ≤ q + b * √D := by
    have t : b * D ≤ b ^ 2 * D := by
      have hb : 1 ≤ b := large
      nlinarith [mul_le_mul_of_nonneg_right (show b ≤ b ^ 2 by nlinarith) pd.le]
    have sq : (b * √D) ^ 2 = b ^ 2 * D := by rw [mul_pow, sq_sqrt pd.le]
    nlinarith [show 0 ≤ b * √D by positivity, show 0 ≤ q * (b * √D) by positivity]
  unfold b at v
  nlinarith [mul_le_mul_of_nonneg_right large pq]

theorem slope {D w u q p v : ℝ} (pd : 0 < D) (pq : 0 ≤ q) (pp : 0 ≤ p)
    (large : 1 ≤ w + u) (diff : D = w - u)
    (shell : w ^ 2 + q ^ 2 = u ^ 2 + p ^ 2) (deriv : v = (p - q) / 2) :
    0 < v ∧ D ≤ v * (4 * q + 2 * √D) := by
  have a := speed pd pq large diff shell
  have eq : (w + u) * D = 2 * v * (p + q) := by rw [deriv, diff]; nlinarith
  have pv : 0 < v := by
    by_contra! h
    nlinarith only [eq, mul_pos (show 0 < w + u by linarith) pd,
      mul_nonpos_of_nonpos_of_nonneg h (add_nonneg pp pq)]
  refine ⟨pv, ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < w + u by linarith)
  nlinarith only [eq, mul_le_mul_of_nonneg_left a pv.le]

/-- A sharp scale estimate using the primitive 4Q log D + 4 sqrt D. -/
theorem primitive {D v : ℝ → ℝ} {a b Q : ℝ} (ab : a < b)
    (cont : ContinuousOn D (Icc a b)) (pos : ∀ x ∈ Icc a b, 0 < D x)
    (der : ∀ x ∈ Ioo a b, HasDerivAt D (v x) x)
    (ineq : ∀ x ∈ Ioo a b, D x ≤ v x * (4 * Q + 2 * √(D x))) :
    b - a ≤ 4 * Q * (log (D b) - log (D a)) + 4 * (√(D b) - √(D a)) := by
  obtain ⟨x, hx, eq⟩ := exists_hasDerivAt_eq_slope
    (fun x => 4 * Q * log (D x) + 4 * √(D x))
    (fun x => 4 * Q * (v x / D x) + 4 * (v x / (2 * √(D x)))) ab
    ((continuousOn_const.mul (cont.log (fun x hx => (pos x hx).ne'))).add
      (continuousOn_const.mul cont.sqrt))
    (fun x hx => by
      have nz := (pos x (Ioo_subset_Icc_self hx)).ne'
      exact (((der x hx).log nz).const_mul _).add (((der x hx).sqrt nz).const_mul _))
  have p := pos x (Ioo_subset_Icc_self hx)
  have one : 1 ≤ 4 * Q * (v x / D x) + 4 * (v x / (2 * √(D x))) := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right (ineq x hx) (sqrt_nonneg (D x)),
      congrArg (fun t => v x * t) (sq_sqrt p.le)]
  rw [eq, le_div_iff₀ (sub_pos.mpr ab)] at one
  linarith

theorem decay {a b Q D ε : ℝ} (pd : 0 < D) (pe : 0 < ε) (pq : 0 < Q)
    (ineq : b - a ≤ 4 * Q * (log ε - log D) + 4 * (√ε - √D))
    (len : 8 * √ε ≤ b - a) :
    D ≤ ε * exp (-(b - a) / (8 * Q)) := by
  apply (log_le_log_iff pd (by positivity : 0 < ε * exp (-(b - a) / (8 * Q)))).mp
  rw [log_mul pe.ne' (exp_pos _).ne', log_exp]
  field_simp
  nlinarith only [ineq, len, sqrt_nonneg D]

/-- Polynomial attenuation away from the terminal scale. The auxiliary
function (e-x)^n D(x) is nondecreasing as long as n D ≤ (e-x) D'. -/
theorem power {D v : ℝ → ℝ} {a b e : ℝ} (n : ℕ) (ab : a ≤ b) (be : b ≤ e)
    (cont : ContinuousOn D (Icc a b))
    (der : ∀ x ∈ Ioo a b, HasDerivAt D (v x) x)
    (ineq : ∀ x ∈ Ioo a b, (n + 1 : ℝ) * D x ≤ (e - x) * v x) :
    (e - a) ^ (n + 1) * D a ≤ (e - b) ^ (n + 1) * D b := by
  have d : ∀ x ∈ Ioo a b, ∃ t ≥ 0,
      HasDerivAt (fun y => (e - y) ^ (n + 1) * D y) t x := by
    intro x hx
    have h := (((hasDerivAt_id' x).const_sub e).pow (n + 1)).mul (der x hx)
    refine ⟨_, ?_, h⟩
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.pow_apply]
    have p : 0 ≤ e - x := sub_nonneg.mpr (hx.2.le.trans be)
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left (ineq x hx) (pow_nonneg p n)]
  choose! v' h dv using d
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (f := fun y => (e - y) ^ (n + 1) * D y) (f' := v')
    (((continuousOn_const.sub continuousOn_id).pow _).mul cont)
    _ _ (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab
  · rw [interior_Icc]
    exact fun x hx => (dv x hx).hasDerivWithinAt
  · rw [interior_Icc]
    exact h

theorem uniform {D v q : ℝ → ℝ} {a e ε : ℝ} (n : ℕ)
    (pe : 0 < ε) (ae : a ≤ e)
    (cont : ContinuousOn D (Icc a e))
    (size : ∀ x ∈ Icc a e, 0 < D x ∧ D x ≤ ε)
    (der : ∀ x ∈ Ioo a e, HasDerivAt D (v x) x)
    (ineq : ∀ x ∈ Ioo a e, 0 < v x ∧ D x ≤ v x * (4 * q x + 2 * √(D x)))
    (flat : ∀ x ∈ Ioo a e, 8 * (n + 1 : ℝ) * q x ≤ e - x) :
    (e - a) ^ (n + 1) * D a ≤ (4 * (n + 1 : ℝ) * √ε) ^ (n + 1) * ε := by
  let b := e - 4 * (n + 1 : ℝ) * √ε
  have bp : b < e := sub_lt_self _ (by positivity)
  by_cases ab : a ≤ b
  · have h := power (D := D) (v := v) n ab bp.le (cont.mono (Icc_subset_Icc le_rfl bp.le))
      (fun x hx => der x ⟨hx.1, hx.2.trans bp⟩) (by
        intro x hx
        have hx' : x ∈ Ioo a e := ⟨hx.1, hx.2.trans bp⟩
        have d := sqrt_le_sqrt (size x (Ioo_subset_Icc_self hx')).2
        have s : (n + 1 : ℝ) * (4 * q x + 2 * √(D x)) ≤ e - x := by
          have i := hx.2
          dsimp [b] at i
          nlinarith only [i, flat x hx', mul_le_mul_of_nonneg_left d
            (by positivity : 0 ≤ (n + 1 : ℝ))]
        obtain ⟨pv, dv⟩ := ineq x hx'
        nlinarith only [mul_le_mul_of_nonneg_right s pv.le,
          mul_le_mul_of_nonneg_left dv (by positivity : 0 ≤ (n + 1 : ℝ))])
    rw [show e - b = 4 * (n + 1 : ℝ) * √ε by unfold b; ring] at h
    exact h.trans (mul_le_mul_of_nonneg_left (size b ⟨ab, bp.le⟩).2 (by positivity))
  · have h := size a (left_mem_Icc.mpr ae)
    have l : e - a ≤ 4 * (n + 1 : ℝ) * √ε := by unfold b at ab; linarith
    exact mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr ae) l _) h.2 h.1.le (by positivity)

end RotationFloorScreen
