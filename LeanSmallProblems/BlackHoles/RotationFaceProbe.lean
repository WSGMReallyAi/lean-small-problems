module
public import LeanSmallProblems.BlackHoles.RotationJointRange

/-! # Moving a logarithmic coordinate on a signed face -/
@[expose] public section
noncomputable section
namespace RotationFaceProbe
open Real

def shift (g t : ℝ) := log (1 + g * exp (2*t)) / g
def speed (g t : ℝ) := 2 * exp (2*t) / (1 + g * exp (2*t))
def accel (g t : ℝ) := 4 * exp (2*t) / (1 + g * exp (2*t)) ^ 2

theorem first {g : ℝ} (hg : 0 < g) (t : ℝ) :
    HasDerivAt (shift g) (speed g t) t := by
  have hd := ((hasDerivAt_id' t).const_mul 2).exp
  have h : 0 < 1 + g * exp (2*t) := by positivity
  unfold shift speed
  convert (((hd.const_mul g).const_add 1).log h.ne').div_const g using 1
  field_simp

theorem second {g : ℝ} (hg : 0 < g) (t : ℝ) :
    HasDerivAt (speed g) (accel g t) t := by
  have hd := ((hasDerivAt_id' t).const_mul 2).exp
  have h : 0 < 1 + g * exp (2*t) := by positivity
  unfold speed accel
  convert (hd.const_mul 2).div ((hd.const_mul g).const_add 1) h.ne' using 1
  field_simp
  ring

theorem probe {g : ℝ} (hg : 0 < g) (t d : ℝ) :
    let b := 2 / (1 + g * exp (2*t))
    let p := b * exp t * d
    ((b - 1)*d)^2 + g*p^2 - d^2 = 0 ∧ p^2 = accel g t * d^2 := by
  intro b p
  unfold p b accel
  have h : 0 < 1 + g * exp (2*t) := by positivity
  rw [show exp (2*t) = exp t * exp t by rw [two_mul, exp_add]] at *
  constructor <;> field_simp <;> ring

theorem bounds {g : ℝ} (hg : 0 < g) (t : ℝ) :
    0 ≤ shift g t ∧ (2*t + log g)/g ≤ shift g t := by
  unfold shift
  constructor
  · exact div_nonneg (log_nonneg (by have := mul_pos hg (exp_pos (2*t)); linarith)) hg.le
  · apply div_le_div_of_nonneg_right _ hg.le
    have e := log_le_log (mul_pos hg (exp_pos (2*t)))
      (show g * exp (2*t) ≤ 1 + g * exp (2*t) by linarith)
    rw [log_mul hg.ne' (exp_pos _).ne', log_exp, add_comm] at e
    exact e

/-- The two rays of the transformed supporting hyperplane bound its slope jump. -/
theorem width {g d j h M v L C B : ℝ} (hg : 0 < g) (hd : 0 ≤ d)
    (lo : ∀ t : ℝ, 0 ≤ t → C - j*t + d*(shift g (-t) - L + v*t) ≤ B)
    (hi : ∀ t : ℝ, 0 ≤ t → C + h*t + d*(shift g t - L - v*t) ≤ B + M*t) :
    2*d ≤ g*(j + (M - h)) := by
  have aux {a b : ℝ} (H : ∀ t : ℝ, 0 ≤ t → a*t ≤ b) : a ≤ 0 := by
    by_contra! ha
    obtain ⟨t,ht⟩ := exists_gt (max 0 (b/a))
    obtain ⟨ht₀,ht₁⟩ := max_lt_iff.mp ht
    linarith [H t ht₀.le, (div_lt_iff₀ ha).mp ht₁]
  have e : d*v - j ≤ 0 := by
    apply aux (b := B - C + d*L)
    intro t ht
    linarith only [lo t ht, mul_nonneg hd (bounds hg (-t)).1]
  have f : h + 2*d/g - d*v - M ≤ 0 := by
    apply aux (b := B - C + d*L - d*log g/g)
    intro t ht
    have H := mul_le_mul_of_nonneg_left (bounds hg t).2 hd
    rw [← mul_div_assoc, mul_add, add_div] at H
    linarith only [hi t ht,H, show d*(2*t)/g = 2*d/g*t by ring]
  rw [mul_comm g, ← div_le_iff₀ hg]
  linarith only [e,f]

end RotationFaceProbe
