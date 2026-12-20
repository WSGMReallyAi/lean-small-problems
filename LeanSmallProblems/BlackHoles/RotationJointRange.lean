module
public import LeanSmallProblems.BlackHoles.RotationJointSharp
public import LeanSmallProblems.BlackHoles.RotationJointMix

/-! # Complete single-row range for the two weighted shifted logarithms -/
@[expose] public section
noncomputable section
namespace RotationJointRange
open RotationJointLog

def weight (a r x u : ℝ) := 1 + a * x ^ 2 + a * r * u ^ 2

def value (g a r x u p q z A B : ℝ) :=
  let X := x * A
  let T := (A + B) * u
  let w := weight a r x u
  (a / 4 * second g r x u p q z X T * w - (a / 4 * first r x u p q z X T) ^ 2) / w ^ 2

theorem small_identity (g x u p q z X T : ℝ) :
    let l := x * p + u * z
    let m := p - 2 * X - 2 * u * q
    let n := -z + 2 * x * q + 2 * T
    first 1 x u p q z X T / 4 = l + x * m - u * n ∧
    second g 1 x u p q z X T / 4 =
      (p ^ 2 + z ^ 2) * weight g 1 x u + g * l ^ 2 + m ^ 2 + n ^ 2 +
      (4 - g) * ((u * p + x * z) ^ 2 + 2 * x ^ 2 * q ^ 2 + 2 * u ^ 2 * z ^ 2) := by
  simp only [first, second, weight]
  constructor <;> ring

theorem small {g : ℝ} (hg : 0 < g) (h : g ≤ 4) (x u p q z A B : ℝ) :
    g * (p ^ 2 + z ^ 2) ≤ value g g 1 x u p q z A B := by
  have hw : 0 < weight g 1 x u := by unfold weight; positivity
  have aux (l m n : ℝ) :
      g * (l + x * m - u * n) ^ 2 ≤ weight g 1 x u * (g * l ^ 2 + m ^ 2 + n ^ 2) := by
    unfold weight
    linarith only [sq_nonneg (m - g * x * l), sq_nonneg (n + g * u * l),
      mul_nonneg hg.le (sq_nonneg (u * m + x * n))]
  obtain ⟨e,f⟩ := small_identity g x u p q z (x * A) ((A + B) * u)
  have h₀ : 0 ≤ 4 - g := by linarith
  have hp : 0 ≤ (4 - g) * ((u * p + x * z) ^ 2 + 2 * x ^ 2 * q ^ 2 + 2 * u ^ 2 * z ^ 2) :=
    by positivity
  unfold value
  dsimp only
  rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, mul_div_assoc, f,
    div_mul_eq_mul_div, mul_div_assoc, e]
  have H := aux (x * p + u * z) (p - 2 * (x * A) - 2 * u * q)
    (-z + 2 * x * q + 2 * ((A + B) * u))
  linarith only [mul_le_mul_of_nonneg_left H hg.le,
    mul_nonneg hg.le (mul_nonneg hp hw.le)]

theorem large {r : ℝ} (hr : 0 < r) (g x u p q z A B : ℝ) :
    value g 4 r x u p q z A B = lap g r x u p q z (x * A) ((A + B) * u) := by
  have hw : 0 < W r x u := by unfold W; positivity
  unfold value lap
  dsimp only
  change (_ * W r x u - _) / W r x u ^ 2 = _
  field_simp

def admits (g : ℝ) : Prop :=
  ∃ l m a b r k : ℝ, 0 < l ∧ 0 < m ∧ 0 < a ∧ 0 < b ∧ 0 < r ∧ 0 < k ∧
    ∀ x y t p q z A B : ℝ, 0 ≤ l * value g a r x (t - x * y) p q z A B +
      m * value g b k y (-t - y * x) q p (-z) B A

theorem range_iff {g : ℝ} (hg : 0 < g) : admits g ↔ g ≤ 8 := by
  constructor
  · rintro ⟨l,m,a,b,r,k,hl,hm,ha,hb,hr,hk,h⟩
    have H : RotationJointSharp.passes g l m a b r k := by
      intro x y t p q A B
      specialize h x y t p q 0 A B
      rw [neg_zero] at h
      exact h
    exact (RotationJointSharp.sharp hl hm ha hb hr hk H).1
  · intro h
    by_cases e : g ≤ 4
    · refine ⟨1,1,g,g,1,1,by norm_num,by norm_num,hg,hg,by norm_num,by norm_num,?_⟩
      intro x y t p q z A B
      rw [one_mul, one_mul]
      exact add_nonneg (le_trans (by positivity) (small hg e ..))
        (le_trans (by positivity) (small hg e ..))
    · have hr : 0 < g / 4 := by positivity
      refine ⟨1,1,4,4,g/4,g/4,by norm_num,by norm_num,by norm_num,by norm_num,hr,hr,?_⟩
      intro x y t p q z A B
      rw [one_mul, one_mul, large hr, large hr]
      apply le_trans _ (paired hr (by linarith) (by linarith : 4 ≤ g) (by linarith) ..)
      unfold W
      positivity

end RotationJointRange
