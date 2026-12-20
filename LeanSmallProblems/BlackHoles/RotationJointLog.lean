module
public import LeanSmallProblems.BlackHoles.RotationTwistCritical

/-! # A central correction in the first logarithm -/
@[expose] public section
noncomputable section
namespace RotationJointLog

def W (r x u : ℝ) := 1 + 4 * x ^ 2 + 4 * r * u ^ 2

def first (r x u p q z X T : ℝ) :=
  8 * x * (p - X) + 8 * r * u * (z - 2 * x * q - T)

/-- X = x A, T = U (A+B). The letter u denotes the shifted centre U. -/
def second (g r x u p q z X T : ℝ) :=
  8 * ((p - X) ^ 2 + X ^ 2 + x ^ 2 * (g * p ^ 2 + (2 - g) * q ^ 2 + 2 * z ^ 2) +
    2 * x * z * q) +
  8 * r * ((z - 2 * x * q - T) ^ 2 + T ^ 2 +
    2 * u ^ 2 * (p ^ 2 + q ^ 2 + 2 * z ^ 2) +
    u * (4 * X * q + 4 * z * x * p - 2 * p * q))

def remQ (g r x u p q z : ℝ) :=
  2 * (g - 4) * x ^ 2 * p ^ 2 + (q - 2 * (r - 1) * x * z) ^ 2 +
  2 * (4 + 2 * r - g) * x ^ 2 * q ^ 2 + 4 * r * (2 - r) * u ^ 2 * q ^ 2 +
  (r + 4 * r * (2 - r) * (x ^ 2 + u ^ 2)) * z ^ 2

def lap (g r x u p q z X T : ℝ) :=
  second g r x u p q z X T / W r x u - (first r x u p q z X T / W r x u) ^ 2

theorem derivatives (g r x u p q z X T : ℝ) :
    let l := 2 * x * p + 2 * r * u * z
    let m := p - 2 * X - 2 * r * u * q
    let n := -z + 2 * x * q + 2 * T
    first r x u p q z X T = 2 * (l + 2 * x * m - 2 * r * u * n) ∧
    second g r x u p q z X T =
      4 * ((p ^ 2 - q ^ 2) * W r x u + remQ g r x u p q z + l ^ 2 + m ^ 2 + r * n ^ 2) := by
  simp only [first, second, W, remQ]
  constructor <;> ring

theorem cauchy {r : ℝ} (hr : 0 < r) (x u l m n : ℝ) :
    (l + 2 * x * m - 2 * r * u * n) ^ 2 ≤ W r x u * (l ^ 2 + m ^ 2 + r * n ^ 2) := by
  unfold W
  linarith [sq_nonneg (m - 2 * x * l), mul_nonneg hr.le (sq_nonneg (n + 2 * u * l)),
    mul_nonneg hr.le (sq_nonneg (2 * x * n + 2 * u * m))]

theorem lower {r : ℝ} (hr : 0 < r) (g x u p q z X T : ℝ) :
    4 * (p ^ 2 - q ^ 2) + 4 * remQ g r x u p q z / W r x u ≤ lap g r x u p q z X T := by
  have h : 0 < W r x u := by unfold W; positivity
  obtain ⟨ha,hb⟩ := derivatives g r x u p q z X T
  unfold lap
  rw [ha,hb]
  field_simp
  linarith only [cauchy hr x u (2 * x * p + 2 * r * u * z)
    (p - 2 * X - 2 * r * u * q) (-z + 2 * x * q + 2 * T)]

theorem remainder {g r : ℝ} (hr : 0 < r) (hu : r ≤ 2) (hg : 4 ≤ g)
    (h : g ≤ 4 + 2 * r) (x u p q z : ℝ) :
    (q - 2 * (r - 1) * x * z) ^ 2 + r * z ^ 2 ≤ remQ g r x u p q z := by
  have h1 := sub_nonneg.mpr hg
  have h2 := sub_nonneg.mpr h
  have h3 := sub_nonneg.mpr hu
  unfold remQ
  linarith [show 0 ≤ 2 * (g - 4) * x ^ 2 * p ^ 2 by positivity,
    show 0 ≤ 2 * (4 + 2 * r - g) * x ^ 2 * q ^ 2 by positivity,
    show 0 ≤ 4 * r * (2 - r) * u ^ 2 * q ^ 2 by positivity,
    show 0 ≤ 4 * r * (2 - r) * (x ^ 2 + u ^ 2) * z ^ 2 by positivity]

/-- Electric and magnetic baseline terms cancel. U and V may be arbitrary. -/
theorem paired {g r : ℝ} (hr : 0 < r) (hu : r ≤ 2) (hg : 4 ≤ g)
    (h : g ≤ 4 + 2 * r) (x y u v p q z X Y T S : ℝ) :
    4 * ((q - 2 * (r - 1) * x * z) ^ 2 + r * z ^ 2) / W r x u +
    4 * ((p - 2 * (r - 1) * y * (-z)) ^ 2 + r * (-z) ^ 2) / W r y v ≤
    lap g r x u p q z X T + lap g r y v q p (-z) Y S := by
  have aux (a b c d e L M : ℝ) :
      4 * (c ^ 2 - d ^ 2) + 4 * ((d - 2 * (r - 1) * a * e) ^ 2 + r * e ^ 2) / W r a b ≤
      lap g r a b c d e L M := by
    have hw : 0 < W r a b := by unfold W; positivity
    apply le_trans _ (lower hr g a b c d e L M)
    have H := remainder hr hu hg h a b c d e
    gcongr
  linarith only [aux x u p q z X T, aux y v q p (-z) Y S]

end RotationJointLog
