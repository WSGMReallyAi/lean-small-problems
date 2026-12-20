module
public import LeanSmallProblems.BlackHoles.RotationJointLog

/-! # Testing an arbitrary comparison which ignores the centre -/
@[expose] public section
noncomputable section
namespace RotationJointObstruction
open Real Set

def gain (g t : ℝ) := 2 * (g - 2) * exp (2 * t) / (1 + g * exp (2 * t))
def rate (g t : ℝ) := 4 * (g - 2) * exp (2 * t) / (1 + g * exp (2 * t)) ^ 2

theorem probe {g : ℝ} (h : 0 < g) (t : ℝ) :
    let b := 2 / (1 + g * exp (2 * t))
    (b - 1) ^ 2 + g * (b * exp t) ^ 2 - 1 = 0 ∧
    (2 - g) * (b * exp t) ^ 2 = -rate g t := by
  intro b
  unfold b rate
  rw [mul_pow, ← Real.exp_natCast_mul]
  norm_num
  have h0 : 0 < 1 + g * exp (2 * t) := by positivity
  constructor <;> field_simp <;> ring

theorem derivative {g : ℝ} (h : 0 < g) (t : ℝ) :
    HasDerivAt (gain g) (rate g t) t := by
  have hd := ((hasDerivAt_id' t).const_mul 2).exp
  have hn : 0 < 1 + g * exp (2 * t) := by positivity
  unfold gain rate
  convert (hd.const_mul (2 * (g - 2))).div ((hd.const_mul g).const_add 1) hn.ne' using 1
  field_simp
  ring

theorem interval {g : ℝ} (h : 4 < g) {a b c : ℝ} (hab : a ≤ b) {u v : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt u (v t) t)
    (hv : ∀ t ∈ Icc a b, rate g t * c ≤ v t) :
    (gain g b - gain g a) * c ≤ u b - u a := by
  have hg : 0 < g := by linarith
  have H (t : ℝ) := (hd t).sub ((derivative hg t).mul_const c)
  have hm : MonotoneOn (fun t => u t - gain g t * c) (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t _ => (H t).continuousAt.continuousWithinAt)
      (fun t _ => (H t).hasDerivWithinAt)
    intro t ht
    exact sub_nonneg.mpr (hv t (interior_subset ht))
  have e := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  dsimp at e
  linarith

/-- A transverse derivative within the indicated fraction of the joint
upper bound on an entire strip rules out a gain larger than one. -/
theorem strip {g M c a b : ℝ} (h : 4 < g) (hab : a ≤ b)
    (hc : M < (gain g b - gain g a) * c)
    (u v w : ℝ → ℝ) (hd : ∀ t, HasDerivAt u (v t) t)
    (hu : ∀ t, 0 ≤ u t ∧ u t ≤ M)
    (hv : ∀ t, rate g t * w t ≤ v t)
    (hw : ∀ t ∈ Icc a b, c ≤ w t) : False := by
  have H : ∀ t ∈ Icc a b, rate g t * c ≤ v t := by
    intro t ht
    have hk : 0 ≤ rate g t := by
      have hg : 0 < g - 2 := by linarith
      unfold rate
      positivity
    exact (mul_le_mul_of_nonneg_left (hw t ht) hk).trans (hv t)
  linarith [interval h hab hd H,(hu a).1,(hu b).2]

theorem total_gain {g : ℝ} (hg : 4 < g) : 1 < 2 * (g - 2) / g := by
  rw [lt_div_iff₀ (by linarith : 0 < g)]
  linarith

end RotationJointObstruction
