module
public import LeanSmallProblems.BlackHoles.RotationFloorPressureWord

/-! # The limiting square-root transfer through a list of plateaux
The first entry of the list is the first plateau encountered from infinity.
The two arguments of a gap need not be bounded away from zero.
-/
@[expose] public section
noncomputable section
namespace RotationFloorStack
open Real

structure Step where
  d : ℝ
  l : ℝ
  hn : 0 ≤ l
  hd : l ≤ d

def jump (a : Step) (r : ℝ) := √(r ^ 2 + a.d ^ 2)

def back (a : Step) (c r : ℝ) := jump a r - c * a.l

def speed (c : ℝ) (r : ℝ) : List Step → ℝ
  | [] => r
  | a :: t => back a c (speed c r t)

def width : List Step → ℝ
  | [] => 0
  | a :: t => a.l + width t

theorem jump_sq (a : Step) (r : ℝ) : jump a r ^ 2 = r ^ 2 + a.d ^ 2 :=
  sq_sqrt (by positivity)

theorem jump_ge (a : Step) (r : ℝ) : r ≤ jump a r ∧ a.d ≤ jump a r := by
  have h : 0 ≤ jump a r := sqrt_nonneg _
  constructor <;> nlinarith [jump_sq a r, sq_nonneg r, sq_nonneg a.d]

theorem jump_diff (a : Step) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    0 ≤ jump a s - jump a r ∧ jump a s - jump a r ≤ s - r := by
  have hi := (jump_ge a s).1
  have lo := (jump_ge a r).1
  have hh : jump a r ≤ jump a s :=
    sqrt_le_sqrt (add_le_add_left (by nlinarith : r^2 ≤ s^2) _)
  refine ⟨sub_nonneg.mpr hh, ?_⟩
  by_contra! bad
  have h₁ := mul_lt_mul_of_pos_right bad
    (by linarith : 0 < jump a s + jump a r)
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add hi lo) (sub_nonneg.mpr hrs)
  nlinarith only [h₁, h₂, jump_sq a r, jump_sq a s]

theorem speed_nonneg {r c : ℝ} (hr : 0 ≤ r) (hc : c ≤ 1) (t : List Step) :
    0 ≤ speed c r t := by
  cases t with
  | nil => exact hr
  | cons a t =>
    simp only [speed, back]
    nlinarith [(jump_ge a (speed c r t)).2, a.hd, a.hn]

theorem widthSensitivity {r c b : ℝ} (hr : 0 ≤ r) (hc : c ≤ b) (hb : b ≤ 1)
    (t : List Step) :
    0 ≤ speed c r t - speed b r t ∧
      speed c r t - speed b r t ≤ (b - c) * width t := by
  induction t with
  | nil => simp [speed, width]
  | cons a t ih =>
    have j := jump_diff a (speed_nonneg hr hb t) (sub_nonneg.mp ih.1)
    simp only [speed, width, back]
    constructor <;> nlinarith [ih.2, j.1, j.2, mul_nonneg (sub_nonneg.mpr hc) a.hn]

theorem exactGap (a : Step) (c r s : ℝ)
    (h : 0 < jump a s + jump a r) :
    back a c s ^ 2 - back a c r ^ 2 =
      (s ^ 2 - r ^ 2) * (1 - 2 * c * a.l / (jump a s + jump a r)) := by
  have eq : s ^ 2 - r ^ 2 = jump a s ^ 2 - jump a r ^ 2 := by
    linarith [jump_sq a s, jump_sq a r]
  rw [eq]
  unfold back
  field_simp
  ring

/-- A uniform lower bound on the gain of the log retention at one turn. -/
theorem strictGain {c b W X L : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b)
    (hW : 0 < W) (hX : W ≤ X) (hL : 0 ≤ L) (pass : b * L < W) :
    (b - c) * L / W ≤ log (1 - c * L / X) - log (1 - b * L / W) := by
  have inc : c * L / X ≤ c * L / W :=
    div_le_div_of_nonneg_left (mul_nonneg hc hL) hW hX
  have p : 0 < 1 - b * L / W := sub_pos.mpr ((div_lt_one hW).mpr pass)
  have q : b * L / W - c * L / W = (b - c) * L / W := by ring
  have rhs := div_nonneg (mul_nonneg (sub_nonneg.mpr hcb) hL) hW.le
  have u : 0 < 1 - c * L / X := by linarith
  have v : 1 - c * L / X ≤ 1 := sub_le_self _ (div_nonneg (mul_nonneg hc hL) (hW.le.trans hX))
  have k := log_le_sub_one_of_pos (div_pos p u)
  rw [log_div p.ne' u.ne'] at k
  have j : (1 - b * L / W) / (1 - c * L / X) ≤ 1 - (b - c) * L / W := by
    rw [div_le_iff₀ u]
    nlinarith [mul_le_mul_of_nonneg_left v rhs]
  linarith

end RotationFloorStack
