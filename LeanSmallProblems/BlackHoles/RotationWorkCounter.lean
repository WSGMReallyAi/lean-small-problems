module
public import LeanSmallProblems.BlackHoles.RotationImbalanceImage

/-! # Dependence of static work fractions on the horizon rod length

For orthogonal augmented rows (-1, αᵢ), put Hᵢ = 1 + ‖αᵢ‖² and c = h/2.
The static solution gives dᵢ = Qᵢ Φᵢ / c.  The normalized first work
fraction is strictly decreasing in c when H₁ Q₁² < H₂ Q₂² and both
charges are nonzero.
-/

@[expose] public section
noncomputable section
namespace RotationWorkCounter

def gap (c x : ℝ) : ℝ := c + Real.sqrt (c ^ 2 + x)

def work (H Q c : ℝ) : ℝ := Q ^ 2 / (c * gap c (H * Q ^ 2))

def fraction (A B Q R c : ℝ) : ℝ :=
  work A Q c / (work A Q c + work B R c)

theorem gap_cross {c d x y : ℝ} (hc : 0 < c) (hcd : c < d)
    (hx : 0 ≤ x) (hxy : x < y) :
    gap c x * gap d y < gap d x * gap c y := by
  have hd := hc.trans hcd
  have hy := hx.trans hxy.le
  have hs : 0 < d ^ 2 - c ^ 2 := by nlinarith
  have step (t : ℝ) (ht : 0 ≤ t) :
      gap d t - gap c t = d - c +
        (d ^ 2 - c ^ 2) / (Real.sqrt (d ^ 2 + t) + Real.sqrt (c ^ 2 + t)) := by
    unfold gap
    rw [← sub_eq_iff_eq_add', eq_div_iff (by positivity)]
    nlinarith only [Real.sq_sqrt (show 0 ≤ d ^ 2 + t by positivity),
      Real.sq_sqrt (show 0 ≤ c ^ 2 + t by positivity)]
  have hdiff : gap d y - gap c y < gap d x - gap c x := by
    rw [step x hx, step y hy]
    apply add_lt_add_right
    apply div_lt_div_of_pos_left hs (by positivity)
    exact add_lt_add (Real.sqrt_lt_sqrt (by positivity) (by linarith))
      (Real.sqrt_lt_sqrt (by positivity) (by linarith))
  have hgap : gap c x < gap c y := by
    unfold gap
    exact add_lt_add_right (Real.sqrt_lt_sqrt (by positivity) (by linarith)) _
  have hinc : 0 < gap d x - gap c x := by
    rw [step x hx]
    exact add_pos (sub_pos.mpr hcd) (by positivity)
  have hpos : 0 < gap c x := by unfold gap; positivity
  nlinarith only [mul_lt_mul_of_pos_left hdiff hpos, mul_lt_mul_of_pos_right hgap hinc]

theorem work_pos {H Q c : ℝ} (hc : 0 < c) (hQ : Q ≠ 0) : 0 < work H Q c := by
  unfold work gap
  positivity

theorem decreasing {A B Q R : ℝ} (ha : 0 ≤ A) (hq : Q ≠ 0) (hr : R ≠ 0)
    (h : A * Q ^ 2 < B * R ^ 2) :
    StrictAntiOn (fraction A B Q R) (Set.Ioi 0) := by
  intro c hc d hd hcd
  change 0 < c at hc
  change 0 < d at hd
  have cross := gap_cross hc hcd (mul_nonneg ha (sq_nonneg Q)) h
  have hw : work A Q d * work B R c < work A Q c * work B R d := by
    unfold work
    rw [div_mul_div_comm, div_mul_div_comm]
    apply div_lt_div_of_pos_left (by positivity) (by unfold gap; positivity)
    convert mul_lt_mul_of_pos_left cross (mul_pos hc hd) using 1 <;> ring
  unfold fraction
  rw [div_lt_div_iff₀ (add_pos (work_pos hd hq) (work_pos hd hr))
    (add_pos (work_pos hc hq) (work_pos hc hr))]
  linarith only [hw]

/-- The only way to lose the rod length dependence for two charged rows. -/
theorem constant_iff {A B Q R : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hq : Q ≠ 0) (hr : R ≠ 0) :
    (∃ l : ℝ, ∀ c : ℝ, 0 < c → fraction A B Q R c = l) ↔
      A * Q ^ 2 = B * R ^ 2 := by
  constructor
  · rintro ⟨l, hl⟩
    rcases lt_trichotomy (A * Q ^ 2) (B * R ^ 2) with h | h | h
    · have hi : fraction A B Q R 2 < fraction A B Q R 1 :=
        decreasing ha hq hr h (by norm_num) (by norm_num) (by norm_num)
      rw [hl 2 (by norm_num), hl 1 (by norm_num)] at hi
      exact (lt_irrefl _ hi).elim
    · exact h
    · have hi : fraction B A R Q 2 < fraction B A R Q 1 :=
        decreasing hb hr hq h (by norm_num) (by norm_num) (by norm_num)
      have swap (c : ℝ) (hc : 0 < c) : fraction B A R Q c = 1 - l := by
        rw [← hl c hc]
        unfold fraction
        rw [add_comm (work B R c), eq_sub_iff_add_eq, ← add_div, add_comm (work B R c)]
        exact div_self (add_pos (work_pos hc hq) (work_pos hc hr)).ne'
      rw [swap 2 (by norm_num), swap 1 (by norm_num)] at hi
      exact (lt_irrefl _ hi).elim
  · intro h
    refine ⟨Q ^ 2 / (Q ^ 2 + R ^ 2), ?_⟩
    intro c hc
    unfold fraction work
    rw [h, ← add_div, div_div_div_cancel_right₀ (by unfold gap; positivity)]

/-- Two exact evaluations for the same Gram matrix (diagonal 3, off-diagonal −1)
and the same charges (10,18). The two rod lengths are 30 and 96. -/
theorem counterexample :
    fraction 4 4 10 18 15 = 5 / 17 ∧ fraction 4 4 10 18 48 = 1 / 4 := by
  norm_num [fraction, work, gap, show Real.sqrt 625 = 25 by
    rw [show (625 : ℝ) = 25 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    show Real.sqrt 1521 = 39 by
      rw [show (1521 : ℝ) = 39 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    show Real.sqrt 2704 = 52 by
      rw [show (2704 : ℝ) = 52 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    show Real.sqrt 3600 = 60 by
      rw [show (3600 : ℝ) = 60 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

theorem not_unique : ¬ ∃ l : ℝ, ∀ c : ℝ, 0 < c → fraction 4 4 10 18 c = l := by
  rintro ⟨l, hl⟩
  have hi := (hl 15 (by norm_num)).trans (hl 48 (by norm_num)).symm
  rw [counterexample.1, counterexample.2] at hi
  norm_num at hi

end RotationWorkCounter
