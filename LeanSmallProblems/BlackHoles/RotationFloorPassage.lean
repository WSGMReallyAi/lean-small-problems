module
public import LeanSmallProblems.BlackHoles.RotationFloorStair
public import Mathlib.Tactic

/-! # Low-k comparison up to a degenerate scalar endpoint
The independent variable is log k. The unknowns p and u are normalized
by the endpoint height, and q,w denote the zero-parameter profile at
the same scalar value. See notes/rotation-arrival.md.
-/
@[expose] public section
noncomputable section
namespace RotationFloorPassage
open Set RotationFloorStair

theorem gain {a k b w u : ℝ} (large : 6 ≤ a) (pos : 0 < k)
    (size : a * k ^ 2 ≤ 1) (pb : 0 ≤ b) (eq : b ^ 2 = 1 + a * k ^ 2)
    (pw : 1 ≤ w) (shell : u ^ 2 ≤ w ^ 2 + k ^ 2) :
    a * k ^ 2 / 4 ≤ w * b - u := by
  have up : b ≤ 2 := by nlinarith
  have base : 1 ≤ b := by nlinarith [mul_nonneg (show 0 ≤ a by linarith) (sq_nonneg k)]
  have low : a * k ^ 2 / 3 ≤ b - 1 := by nlinarith
  have hi : u ≤ w + k ^ 2 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right pw (sq_nonneg k), sq_nonneg (k ^ 2)]
  nlinarith only [low, hi, mul_le_mul_of_nonneg_right pw (sub_nonneg.mpr base),
    mul_le_mul_of_nonneg_right large (sq_nonneg k)]

theorem boundarySign {a k p q w u v : ℝ} (large : 6 ≤ a) (pos : 0 < k)
    (size : a * k ^ 2 ≤ 1) (pp : 0 < p) (pq : 0 < q) (pw : 1 ≤ w)
    (shell : u ^ 2 + p ^ 2 = k ^ 2 + w ^ 2 + q ^ 2)
    (hit : (1 + a * k ^ 2) * q ^ 2 = p ^ 2) (slope : -(1 / 32) ≤ v) :
    0 < q * (w * p - u * q + 2 * a * k ^ 2 * p * v) := by
  let b := p / q
  have pb : 0 < b := by unfold b; positivity
  have e : b ^ 2 = 1 + a * k ^ 2 := by
    unfold b
    rw [div_pow, div_eq_iff (by positivity : q ^ 2 ≠ 0)]
    exact hit.symm
  have pa : 0 < a := by linarith
  have h : u ^ 2 ≤ w ^ 2 + k ^ 2 := by
    nlinarith only [shell, hit, mul_nonneg (show 0 ≤ a * k ^ 2 by positivity) (sq_nonneg q)]
  have low := gain large pos size pb.le e pw h
  have vb : -(1 / 16) ≤ b * v := by nlinarith
  have t : 0 < w * b - u + 2 * a * k ^ 2 * b * v := by
    nlinarith only [low, mul_le_mul_of_nonneg_left vb (show 0 ≤ a * k ^ 2 by positivity),
      show 0 < a * k ^ 2 by positivity]
  have r : b * q = p := div_mul_cancel₀ _ pq.ne'
  apply mul_pos pq
  rw [← r]
  nlinarith only [mul_pos t pq]

/-- g is F' at the current scalar, v is the scalar derivative of q. -/
theorem derivative {k p q : ℝ → ℝ} {s u w a v g : ℝ}
    (pu : 0 < u) (dk : HasDerivAt k (k s) s)
    (dp : HasDerivAt p (p s + g / u) s)
    (dq : HasDerivAt q (2 * p s * v / u) s)
    (ref : 2 * q s * v = w * q s + g)
    (hit : (1 + a * k s ^ 2) * q s ^ 2 = p s ^ 2) :
    HasDerivAt (fun t => (1 + a * k t ^ 2) * q t ^ 2 - p t ^ 2)
      (2 * (q s * (w * p s - u * q s + 2 * a * k s ^ 2 * p s * v)) / u) s := by
  convert (((((dk.pow 2).const_mul a).const_add 1).mul (dq.pow 2)).sub (dp.pow 2)) using 1
  simp only [Pi.pow_apply]
  field_simp
  linear_combination -2 * u * hit - 2 * p s * ref

theorem lowK {k p q u w v g : ℝ → ℝ} {a l r : ℝ} (lr : l ≤ r)
    (large : 6 ≤ a) (initial : 1 ≤ a * q l ^ 2)
    (order : w l ≤ u l) (base : 1 ≤ w l)
    (cont : ContinuousOn (fun s => (1 + a * k s ^ 2) * q s ^ 2 - p s ^ 2) (Icc l r))
    (shell : ∀ s ∈ Icc l r, u s ^ 2 + p s ^ 2 = k s ^ 2 + w s ^ 2 + q s ^ 2)
    (pos : ∀ s ∈ Ico l r, 0 < k s ∧ 0 < p s ∧ 0 < q s ∧ 0 < u s ∧ 1 ≤ w s)
    (size : ∀ s ∈ Ico l r, a * k s ^ 2 ≤ 1)
    (slope : ∀ s ∈ Ico l r, -(1 / 32) ≤ v s)
    (dk : ∀ s ∈ Ico l r, HasDerivAt k (k s) s)
    (dp : ∀ s ∈ Ico l r, HasDerivAt p (p s + g s / u s) s)
    (dq : ∀ s ∈ Ico l r, HasDerivAt q (2 * p s * v s / u s) s)
    (ref : ∀ s ∈ Ico l r, 2 * q s * v s = w s * q s + g s) :
    p r ^ 2 ≤ (1 + a * k r ^ 2) * q r ^ 2 := by
  apply sub_nonneg.mp
  refine noDown (f := fun s => (1 + a * k s ^ 2) * q s ^ 2 - p s ^ 2) lr cont ?_ ?_
  · nlinarith only [shell l (left_mem_Icc.mpr lr),
      mul_le_mul_of_nonneg_left initial (sq_nonneg (k l)),
      pow_le_pow_left₀ (by linarith : 0 ≤ w l) order 2]
  · intro s hs eq
    have hit := sub_eq_zero.mp eq
    obtain ⟨pk, pp, pq, pu, pw⟩ := pos s hs
    have d := derivative pu (dk s hs) (dp s hs) (dq s hs) (ref s hs) hit
    have b := boundarySign large pk (size s hs) pp pq pw
      (shell s (Ico_subset_Icc_self hs)) hit (slope s hs)
    exact ⟨_, div_pos (mul_pos (by norm_num) b) pu, d⟩

end RotationFloorPassage
