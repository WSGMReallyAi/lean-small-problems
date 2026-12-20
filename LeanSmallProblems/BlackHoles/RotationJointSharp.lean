module
public import LeanSmallProblems.BlackHoles.RotationJointLog

/-! # Necessary conditions from two families of first derivatives -/
@[expose] public section
noncomputable section
namespace RotationJointSharp
open Filter Topology

/-- Laplacian of one logarithm in the test directions with Z = 0. -/
def test (g a r x u p q A B : ℝ) :=
  let X := x * A
  let T := (A + B) * u
  let w := 1 + a * x ^ 2 + a * r * u ^ 2
  (a / 4 * RotationJointLog.second g r x u p q 0 X T * w -
    (a / 4 * RotationJointLog.first r x u p q 0 X T) ^ 2) / w ^ 2

def passes (g l m a b r k : ℝ) : Prop :=
  ∀ x y z p q A B : ℝ, 0 ≤ l * test g a r x (z - x * y) p q A B +
    m * test g b k y (-z - y * x) q p B A

def one (g a r d : ℝ) :=
  (2 * a ^ 2 * (-g + 2 * r + 2) + 4 * a * d ^ 2 * r * (a * r + 1)
    - 2 * a * d * (a * g * r - 4 * a * r + g - 2 * r - 2)) /
    (a * d * r + a + d) ^ 2

theorem one_eq {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : 0 < t) (g : ℝ) :
    test g a r t 1 0 1 0 (-t) =
    one g a r (1 / t ^ 2) := by
  unfold test one RotationJointLog.second RotationJointLog.first
  dsimp only
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  ring

def two (g a k d : ℝ) :=
  (64 * a ^ 2 * k ^ 2 + 2 * a * d ^ 4 * (2 * k + 1) * (a * k + 1)
    + 2 * a * d ^ 3 * (a * g * k + 16 * a * k ^ 2 + 4 * a * k - a + g + 10 * k + 2)
    + 2 * a * d ^ 2 * (4 * a * g * k + a * g + 48 * a * k ^ 2 + 4 * a * k - 2 * a + 16 * k + 2)
    + 8 * a * d * k * (a * g + 16 * a * k + 2)) /
    (a * d ^ 2 * k + 4 * a * d * k + a * d + 4 * a * k + d ^ 2) ^ 2

theorem two_eq {a k t : ℝ} (ha : 0 < a) (hk : 0 < k) (ht : 0 < t) (g : ℝ) :
    test g a k t (-1 - 2 * t ^ 2) 1 0 (-t) 0 =
    two g a k (1 / t ^ 2) := by
  unfold test two RotationJointLog.second RotationJointLog.first
  dsimp only
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  ring

def three (g a r k d : ℝ) :=
  (4 * a ^ 2 * r ^ 2 + 2 * a * d ^ 4
    - 2 * a * d ^ 3 * (a - g - 2 * k)
    + 2 * a * d ^ 2 * (a * g - 2 * a * k + a * r + 2 * k ^ 2 + 2 * r)
    + 2 * a * d * r * (a * g - 2 * a * k + 2 * a + 2 * k ^ 2)) /
    (a * d + a * r + d ^ 2) ^ 2

theorem three_eq {a r k t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : 0 < t) (g : ℝ) :
    test g a r t (-t ^ 2) 1 0 (-k * t) 0 =
    three g a r k (1 / t ^ 2) := by
  unfold test three RotationJointLog.second RotationJointLog.first
  dsimp only
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  ring

def four (g a k d : ℝ) :=
  (-4 * a ^ 2 * k ^ 2 * (k - 1)
    - 2 * a * d ^ 3 * (g - 4 * k - 2)
    - 2 * a * d ^ 2 * (a * g - 4 * a * k - 2 * a - 4 * k ^ 2 - 2 * k)
    - 2 * a * d * k * (a * g - 4 * a - 2 * k ^ 2)) /
    (a * d + a * k + d ^ 2) ^ 2

theorem four_eq {a k t : ℝ} (ha : 0 < a) (hk : 0 < k) (ht : 0 < t) (g : ℝ) :
    test g a k t (-t ^ 2) 0 1 0 (-k * t) =
    four g a k (1 / t ^ 2) := by
  unfold test four RotationJointLog.second RotationJointLog.first
  dsimp only
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  ring

theorem at_zero (f : ℝ → ℝ) (hf : ContinuousAt f 0)
    (h : ∀ t : ℝ, 0 < t → 0 ≤ f (1 / t ^ 2)) : 0 ≤ f 0 := by
  apply ge_of_tendsto (hf.continuousWithinAt (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with d hd
  change 0 < d at hd
  have hi := h (Real.sqrt (1 / d)) (by positivity)
  rwa [Real.sq_sqrt (by positivity), one_div, one_div, inv_inv] at hi

theorem limits {g l m a b r k : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hk : 0 < k)
    (H : passes g l m a b r k) :
    0 ≤ l * (2 * (2 + 2 * r - g)) + 4 * m ∧ 0 ≤ l + m * (1 - k) := by
  have h₁ := at_zero (fun d => l * one g a r d + m * two g b k d)
    (by unfold one two; fun_prop (disch := positivity)) (by
      intro t ht
      rw [← one_eq ha hr ht, ← two_eq hb hk ht]
      have e := H t t (1 + t ^ 2) 0 1 0 (-t)
      rwa [show 1 + t ^ 2 - t * t = 1 by ring,
        show -(1 + t ^ 2) - t * t = -1 - 2 * t ^ 2 by ring] at e)
  have h₂ := at_zero (fun d => l * three g a r k d + m * four g b k d)
    (by unfold three four; fun_prop (disch := positivity)) (by
      intro t ht
      rw [← three_eq ha hr ht, ← four_eq hb hk ht]
      have e := H t t 0 1 0 (-k * t) 0
      rwa [neg_zero, show (0 : ℝ) - t * t = -t ^ 2 by ring] at e)
  norm_num [one, two, three, four] at h₁ h₂
  field_simp at h₁ h₂
  constructor <;> linarith

theorem sharp {g l m a b r k : ℝ} (hl : 0 < l) (hm : 0 < m)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hk : 0 < k) (H : passes g l m a b r k) :
    g ≤ 8 ∧ (g = 8 → l = m ∧ r = 2 ∧ k = 2) := by
  have dual : passes g m l b a k r := by
    intro x y z p q A B
    have e := H y x (-z) q p B A
    rw [neg_neg, add_comm] at e
    exact e
  obtain ⟨h₁,h₂⟩ := limits ha hb hr hk H
  obtain ⟨h₃,h₄⟩ := limits hb ha hk hr dual
  constructor
  · apply le_of_mul_le_mul_left _ (add_pos hl hm)
    linarith
  · intro he
    subst g
    have e : l = m := by linarith
    subst m
    refine ⟨rfl, mul_left_cancel₀ hl.ne' ?_, mul_left_cancel₀ hl.ne' ?_⟩ <;> linarith

end RotationJointSharp
