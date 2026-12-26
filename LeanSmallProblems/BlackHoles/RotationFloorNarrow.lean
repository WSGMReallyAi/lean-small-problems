module
public import LeanSmallProblems.BlackHoles.RotationFloorReset

/-! # From a blocked interval of shots to a quadratic width bound
See notes/rotation-shoot.md for the radial hypotheses and analytic steps.
-/
@[expose] public section
noncomputable section
namespace RotationFloorNarrow
open Set Real Finset

/-- Initialization uses the W gap plus the squared k weighted by the
available pre-interval length. This does not assume a lower bound
on the W gap at its left edge. -/
theorem seed {E L k t Y c : ℝ} (pe : 0 ≤ E) (pt : 0 ≤ t) (tl : t ≤ L)
    (_pc : 0 ≤ c) (uc : c ≤ 1)
    (growth : E + c * k ^ 2 * t ≤ Y) :
    c * (E + L * k ^ 2) * t ≤ L * Y := by
  have h := mul_le_mul_of_nonneg_left tl pe
  nlinarith only [mul_le_mul_of_nonneg_right uc (mul_nonneg pe pt), h,
    mul_le_mul_of_nonneg_left growth (pt.trans tl)]

theorem atCenter {E L k x c C : ℝ} (pl : 0 < L) (pc : 0 < c)
    (pk : L * k ^ 2 ≤ C * x) (co : c * x ≤ E) (pp : 0 ≤ C) :
    k ^ 2 ≤ C / c * E / L := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left pk pc.le, mul_le_mul_of_nonneg_left co pp]

theorem removeCap {G E L C q : ℝ} (pl : 0 < L) (pc : 0 < C) (_pq : 0 < q)
    (small : C * E < q) (thin : E ≤ L)
    (hit : min G (q * L) ≤ C * E ^ 2) (pe : 0 ≤ E) :
    G ≤ C * E ^ 2 := by
  rcases le_total G (q * L) with h|h
  · rwa [min_eq_left h] at hit
  rw [min_eq_right h] at hit
  nlinarith [mul_lt_mul_of_pos_right small pl,
    mul_le_mul_of_nonneg_left thin (show 0 ≤ C * E by positivity)]

/-- The clock gain bounds the initial mass gap by the local speed gap. -/
theorem returnGap {G m u b e t f w : ℝ} (pw : 0 < w) (ub : w ≤ 1)
    (pu : 0 < u) (pm : 0 ≤ m) (tf : t = e + f)
    (norm : b * w = u * exp t) (reach : b * m ≤ u * G) :
    exp (e / 2) * √m ≤ exp (-f / 2) * √G := by
  have pb : 0 < b := pos_of_mul_pos_left (norm.symm ▸ mul_pos pu (exp_pos t)) pw.le
  have l : exp t * m ≤ G := by
    apply le_of_mul_le_mul_left _ pu
    nlinarith only [reach, congrArg (fun z => z * m) norm,
      mul_le_mul_of_nonneg_right ub (mul_nonneg pb.le pm)]
  have k := sqrt_le_sqrt l
  rw [sqrt_mul (exp_pos _).le, ← exp_half] at k
  have h := mul_le_mul_of_nonneg_left k (exp_pos (-f / 2)).le
  rwa [← mul_assoc, ← exp_add, show -f / 2 + t / 2 = e / 2 by linarith] at h


/-- Charge an entire high-loss component using its two extreme endpoints. -/
theorem shadow {H J u G B L C : ℝ}
    (eq : H - u = G) (h : G ≤ C * L ^ 2)
    (j : u - J ≤ B) (b : B ≤ C * L) (pc : 0 ≤ C) (pl : 0 ≤ L) (ul : L ≤ 1) :
    H - J ≤ 2 * C * L := by
  nlinarith [mul_le_mul_of_nonneg_left (show L ^ 2 ≤ L by nlinarith) pc]

end RotationFloorNarrow
