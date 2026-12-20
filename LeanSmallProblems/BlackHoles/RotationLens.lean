module
public import LeanSmallProblems.BlackHoles.RotationDropMetric

/-! # Inversion identity for the joint logarithm, one real direction -/
@[expose] public section
noncomputable section
namespace RotationLens

def den (d t : ℝ) := (1 + d) ^ 2 + t ^ 2
def lin (d t l r c z : ℝ) :=
  (den d t - 2 * (1 + d)) * l - 2 * (t * z + (1 + d) * r + t * c)
def dual (d t l r c z : ℝ) :=
  (den d t - 2 * (1 + d)) * z + 2 * (t * l - (1 + d) * c + t * r)
def num (w t h a b u v : ℝ) :=
  2 * (a ^ 2 + b ^ 2 + w * u + t * v) * h - 4 * (w * a + t * b) ^ 2

theorem inversion (d t l r c z p : ℝ) :
    let k := p + 2 * z ^ 2
    let h := den d t
    num (1 + d) t h (2 * (r - d * l)) (2 * (z + c - t * l))
      (2 * (p - 2 * z * c - 2 * l * (r - d * l) + d * k))
      (4 * t * l ^ 2 + 2 * t * k - 4 * l * c + 4 * z * r) =
    2 * (k * h ^ 2 + ((l ^ 2 + p + z ^ 2) * h ^ 2 - lin d t l r c z ^ 2) +
        dual d t l r c z ^ 2) := by
  dsimp [num, lin, dual, den]
  ring

/-- Subtract the divergence of 4 w V / H before estimating the error. -/
theorem drift (d t l r c z v m u b j : ℝ) :
    let w := 1 + d
    let h := den d t
    let a := 2 * (r - d * l)
    let y := 2 * (z + c - t * l)
    num w t h (a + 2 * v) y (u + 2 * j - 4 * l * v) (b - 4 * m) -
      (4 * (w * j + (a + 2 * v) * v) * h - 8 * w * v * (w * (a + 2 * v) + t * y)) =
    num w t h a y u b +
      8 * v * ((t ^ 2 - w ^ 2) * (l + r) - 2 * w * t * (z + c)) - 8 * t * m * h := by
  dsimp [num, den]
  ring

theorem cross {d t r c z p : ℝ} (hd0 : 0 ≤ d) (hp : 0 ≤ p) (hg : r ^ 2 + c ^ 2 ≤ d * p) :
    (2 * (t * z + (1 + d) * r + t * c)) ^ 2 ≤
      (den d t ^ 2 - (den d t - 2 * (1 + d)) ^ 2) * (p + z ^ 2) := by
  have he : 0 ≤ den d t := by unfold den; positivity
  have h₁ := mul_le_mul_of_nonneg_left hg he
  have h₂ : ((1 + d) * r + t * c) ^ 2 ≤ den d t * (d * p) := by
    unfold den at *
    linarith only [h₁, sq_nonneg ((1 + d) * c - t * r)]
  rw [show den d t ^ 2 - (den d t - 2 * (1 + d)) ^ 2 =
        4 * (t ^ 2 + den d t * d) by unfold den; ring]
  have hd : 0 ≤ den d t * d := by
    exact mul_nonneg he hd0
  rcases hd.eq_or_lt with hb|hb
  · rw [← mul_assoc, ← hb, zero_mul] at h₂
    have hm : (1 + d) * r + t * c = 0 := by nlinarith
    rw [← hb, add_zero, add_assoc (t * z), hm]
    nlinarith only [mul_nonneg (sq_nonneg t) hp]
  · rw [← mul_assoc] at h₂
    have hc := RotationDropMetric.squeeze (a := t) (x := z) hb h₂
    linarith only [hc]

theorem contract {a b h e : ℝ} (l : ℝ) (he : 0 ≤ e) (ha : a ^ 2 ≤ h ^ 2)
    (hb : b ^ 2 ≤ (h ^ 2 - a ^ 2) * e) :
    let g := h ^ 2 * (l ^ 2 + e) - (a * l - b) ^ 2
    0 ≤ g ∧ (h ^ 2 - a ^ 2) * l ^ 2 ≤ 2 * (g + h ^ 2 * e) := by
  dsimp
  rcases ha.eq_or_lt with h₀|h₀
  · rw [h₀, sub_self, zero_mul] at hb
    have h₁ : b = 0 := by nlinarith
    rw [h₁, sub_zero, mul_pow, h₀]
    constructor <;> linarith only [mul_nonneg (sq_nonneg h) he]
  have hp := sub_pos.mpr h₀
  have hg := RotationDropMetric.squeeze (x := l) (a := a) hp
    (show (-b) ^ 2 ≤ (h ^ 2 - a ^ 2) * e by simpa)
  constructor
  · linarith only [hg]
  apply le_of_mul_le_mul_left _ hp
  linarith only [sq_nonneg ((h ^ 2 - a ^ 2) * l + 2 * a * b),
    mul_le_mul_of_nonneg_left hb (sq_nonneg h),
    mul_le_mul_of_nonneg_left hb (sq_nonneg a), mul_nonneg (sq_nonneg (h ^ 2 - a ^ 2)) he]

theorem margin {d t l r c z p : ℝ} (hd : 0 ≤ d) (hp : 0 ≤ p)
    (hg : r ^ 2 + c ^ 2 ≤ d * p) :
    let h := den d t
    let k := p + 2 * z ^ 2
    k * h ^ 2 + 2 * d * h * l ^ 2 ≤
      2 * (k * h ^ 2 + ((l ^ 2 + p + z ^ 2) * h ^ 2 - lin d t l r c z ^ 2) +
        dual d t l r c z ^ 2) := by
  have he : 0 ≤ den d t := by unfold den; positivity
  have ha : 4 * d * den d t ≤ den d t ^ 2 - (den d t - 2 * (1 + d)) ^ 2 := by
    unfold den
    linarith only [sq_nonneg t]
  have hh := contract l (show 0 ≤ p + z ^ 2 by positivity)
    (show (den d t - 2 * (1 + d)) ^ 2 ≤ den d t ^ 2 by
      linarith only [ha, mul_nonneg hd he]) (cross (t := t) (z := z) hd hp hg)
  dsimp [lin] at *
  linarith only [hh.1, hh.2, mul_le_mul_of_nonneg_right ha (sq_nonneg l),
    sq_nonneg (dual d t l r c z), sq_nonneg (z * den d t)]

end RotationLens
